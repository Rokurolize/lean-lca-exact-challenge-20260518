/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionCosimplicial
import LeanLCAExactChallenge.Infinity.CoherentNerveRightMappingExtraction

/-! # Right mapping spaces as generalized singular complexes

A simplex of the right mapping space determines a coherent simplex with constant source face.
Its enriched Hom maps therefore descend through the right-resolution pushout to a map into the
original enriched Hom object.  These maps are simplicially natural.  For a coherent right cone,
the resulting resolution map is exactly precomposition by the resolution coordinate, so the
existing coherent-Hom comparison agrees strictly with the standard generalized-singular
comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory Simplicial

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]


lemma enrichedFunctor_map_heq_of_functor_eq
    {D E : Type u} [Category.{u} D] [Category.{u} E]
    [CategoryTheory.SimplicialCategory D] [CategoryTheory.SimplicialCategory E]
    {F G : CategoryTheory.EnrichedFunctor SSet D E}
    (h : F = G) (a b : D) : HEq (F.map a b) (G.map a b) := by
  subst G
  rfl

noncomputable def rightResolutionSingularComparison (K : SSet.{u}) :
    K ⟶ generalizedSingular rightResolutionCosimplicial K :=
  standardToGeneralizedSingular rightResolutionCoordinateNatTrans K

@[simp]
theorem rightResolutionSingularComparison_app
    (K : SSet.{u}) (n : ℕ) (x : K.obj (op (SimplexCategory.mk n))) :
    (rightResolutionSingularComparison K).app _ x =
      rightResolutionCoordinateNatTrans.app (SimplexCategory.mk n) ≫
        SSet.yonedaEquiv.symm x := by
  exact standardToGeneralizedSingular_app _ _ _ _

theorem rightMappingSpaceCoherentSimplex_source_object
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    (rightMappingSpaceCoherentSimplex C z).obj
        (rightResolutionSourceVertex n k) = X := by
  have h := rightMappingSpaceCoherentSimplex_initial_face C z
  let a := CategoryTheory.SimplicialThickening.mk (ULift.up k)
  let sigma := rightMappingSpaceCoherentSimplex C z
  let p := (rightMappingSpaceToPoint (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
      (op (SimplexCategory.mk n)) z
  have hobj := congrArg (fun s => s.obj a) h
  have hleft :
      ((CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op sigma).obj a =
        sigma.obj (rightResolutionSourceVertex n k) := by
    change sigma.obj
        ((CategoryTheory.SimplicialThickening.functor
          (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap).obj a) =
      sigma.obj (rightResolutionSourceVertex n k)
    apply congrArg sigma.obj
    apply congrArg CategoryTheory.SimplicialThickening.mk
    apply ULift.ext
    apply Fin.ext
    simp [a, SimplexCategory.δ]
  have hright :
      ((endpointVertex (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X)).app (op (SimplexCategory.mk n)) p).obj a = X := by
    rfl
  exact hleft.symm.trans (hobj.trans hright)


def rightResolutionFinalVertex (n : ℕ) : Fin (n + 2) := Fin.last (n + 1)

def rightResolutionInitialVertex (n : ℕ) : Fin (n + 2) := 0

lemma rightResolutionInitialVertex_ne_final (n : ℕ) :
    rightResolutionInitialVertex n ≠ rightResolutionFinalVertex n := by
  simp [rightResolutionInitialVertex, rightResolutionFinalVertex]

lemma rightResolutionSourceIndex_ne_final (n : ℕ) (k : Fin (n + 1)) :
    k.castSucc ≠ rightResolutionFinalVertex n := by
  intro h
  have := congrArg Fin.val h
  simp [rightResolutionFinalVertex] at this
  omega

noncomputable def rightResolutionPrefixInsertMap (n : ℕ) (k : Fin (n + 1)) :
    CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) (rightResolutionInitialVertex n)
            (rightResolutionInitialVertex_ne_final n)))
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) k.castSucc
            (rightResolutionSourceIndex_ne_final n k)))) ⟶
      CategoryTheory.nerve
        (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) :=
  CoherentNervePathFiltration.insertVertexPathNerveMap
    (rightResolutionFinalVertex n)
    (rightResolutionInitialVertex_ne_final n)
    (rightResolutionSourceIndex_ne_final n k)

noncomputable def rightResolutionPrefixDeleteMap (n : ℕ) (k : Fin (n + 1)) :
    CategoryTheory.nerve
        (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) ⟶
      CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) (rightResolutionInitialVertex n)
            (rightResolutionInitialVertex_ne_final n)))
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) k.castSucc
            (rightResolutionSourceIndex_ne_final n k)))) :=
  CoherentNervePathFiltration.deleteVertexPathNerveMap
    (rightResolutionFinalVertex n)
    (rightResolutionInitialVertex_ne_final n)
    (rightResolutionSourceIndex_ne_final n k)

@[reassoc (attr := simp)]
theorem rightResolutionPrefixInsertDelete (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionPrefixInsertMap.{u} n k ≫
        rightResolutionPrefixDeleteMap.{u} n k = 𝟙 _ := by
  exact CoherentNervePathFiltration.insertVertexPathNerveMap_deleteVertexPathNerveMap
    (rightResolutionFinalVertex n)
    (rightResolutionInitialVertex_ne_final n)
    (rightResolutionSourceIndex_ne_final n k)

@[reassoc (attr := simp)]
theorem rightResolutionPrefixDeleteInsert (n : ℕ) (k : Fin (n + 1)) :
    rightResolutionPrefixDeleteMap.{u} n k ≫
        rightResolutionPrefixInsertMap.{u} n k = 𝟙 _ := by
  apply CategoryTheory.NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  exact CategoryTheory.Functor.ext
    (h_obj := fun a => by
      apply CoherentNervePathFiltration.insert_deletePathVertex
      intro hl
      have hle := (x.obj a).le_right (ULift.up (rightResolutionFinalVertex n)) hl
      change rightResolutionFinalVertex n ≤ k.castSucc at hle
      exact (rightResolutionSourceIndex_ne_final n k) (le_antisymm (Fin.le_last _) hle))
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

noncomputable def rightResolutionPrefixPathIso (n : ℕ) (k : Fin (n + 1)) :
    CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) (rightResolutionInitialVertex n)
            (rightResolutionInitialVertex_ne_final n)))
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) k.castSucc
            (rightResolutionSourceIndex_ne_final n k)))) ≅
      CategoryTheory.nerve
        (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k) where
  hom := rightResolutionPrefixInsertMap n k
  inv := rightResolutionPrefixDeleteMap n k
  hom_inv_id := rightResolutionPrefixInsertDelete n k
  inv_hom_id := rightResolutionPrefixDeleteInsert n k


theorem rightMappingSpaceResolutionPrefixMap
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    (rightMappingSpaceCoherentSimplex C z).map
        (extractionFirst n) (rightResolutionSourceVertex n k) ≫
      eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (rightMappingSpaceCoherentSimplex_first C z)
        (rightMappingSpaceCoherentSimplex_source_object C z k)) =
      SemiCartesianMonoidalCategory.toUnit
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)) ≫
        eId SSet X := by
  let sigma := rightMappingSpaceCoherentSimplex C z
  let l := rightResolutionFinalVertex n
  let i := rightResolutionInitialVertex n
  let j := k.castSucc
  let hli := rightResolutionInitialVertex_ne_final n
  let hlj := rightResolutionSourceIndex_ne_final n k
  let a' := CategoryTheory.SimplicialThickening.mk
    (ULift.up (CoherentNervePathFiltration.deleteFinVertex l i hli))
  let b' := CategoryTheory.SimplicialThickening.mk
    (ULift.up (CoherentNervePathFiltration.deleteFinVertex l j hlj))
  let p := (rightMappingSpaceToPoint (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
      (op (SimplexCategory.mk n)) z
  let tau := (endpointVertex (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X)).app (op (SimplexCategory.mk n)) p
  have hface := rightMappingSpaceCoherentSimplex_initial_face C z
  have hmapHeq : HEq
      (((CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op sigma).map a' b')
      (tau.map a' b') :=
    enrichedFunctor_map_heq_of_functor_eq hface a' b'
  have hconst :
      tau.map a' b' =
        SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (a' ⟶ b')) ≫
          eId SSet X := by
    rfl
  have hins := CoherentNervePathFiltration.insertVertexPathNerveMap_comp_enrichedMap_heq
    C l hli hlj sigma
  let eXX := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightMappingSpaceCoherentSimplex_first C z)
    (rightMappingSpaceCoherentSimplex_source_object C z k)
  have htransport : HEq
      (rightResolutionPrefixInsertMap.{u} n k ≫
        (sigma.map (extractionFirst n) (rightResolutionSourceVertex n k) ≫
          eqToHom eXX))
      (rightResolutionPrefixInsertMap.{u} n k ≫
        sigma.map (extractionFirst n) (rightResolutionSourceVertex n k)) := by
    simpa only [Category.assoc] using
      (CategoryTheory.comp_eqToHom_heq
        (rightResolutionPrefixInsertMap.{u} n k ≫
          sigma.map (extractionFirst n) (rightResolutionSourceVertex n k)) eXX)
  have htotal : HEq
      (rightResolutionPrefixInsertMap.{u} n k ≫
        (sigma.map (extractionFirst n) (rightResolutionSourceVertex n k) ≫
          eqToHom eXX))
      (SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (a' ⟶ b')) ≫
        eId SSet X) :=
    htransport.trans (hins.trans (hmapHeq.trans (heq_of_eq hconst)))
  letI : IsIso (rightResolutionPrefixInsertMap.{u} n k) :=
    (rightResolutionPrefixPathIso.{u} n k).isIso_hom
  apply (cancel_epi (rightResolutionPrefixInsertMap.{u} n k)).1
  let constExact := SemiCartesianMonoidalCategory.toUnit
    (CategoryTheory.nerve
      (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k)) ≫ eId SSet X
  have hconst :
      rightResolutionPrefixInsertMap.{u} n k ≫ constExact =
        SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (a' ⟶ b')) ≫
          eId SSet X := by
    rw [← Category.assoc]
    congr 1
  exact eq_of_heq (htotal.trans (heq_of_eq hconst.symm))

noncomputable def rightMappingSpaceResolutionFullMap
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionFull.{u} n ⟶ (X ⟶[SSet] Y) :=
  (rightMappingSpaceCoherentSimplex C z).map
      (extractionFirst n) (extractionLast n) ≫
    eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
      (rightMappingSpaceCoherentSimplex_first C z)
      (rightMappingSpaceCoherentSimplex_last C z))

noncomputable def rightMappingSpaceResolutionSuffixMap
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    rightResolutionSuffix.{u} n k ⟶ (X ⟶[SSet] Y) :=
  (rightMappingSpaceCoherentSimplex C z).map
      (rightResolutionSourceVertex n k) (extractionLast n) ≫
    eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
      (rightMappingSpaceCoherentSimplex_source_object C z k)
      (rightMappingSpaceCoherentSimplex_last C z))


theorem rightMappingSpaceResolutionFactor_condition
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    CategoryTheory.eComp SSet
        (extractionFirst.{u} n) (rightResolutionSourceVertex.{u} n k)
          (extractionLast.{u} n) ≫
      rightMappingSpaceResolutionFullMap C z =
    SemiCartesianMonoidalCategory.snd
        (CategoryTheory.nerve
          (extractionFirst.{u} n ⟶ rightResolutionSourceVertex.{u} n k))
        (rightResolutionSuffix.{u} n k) ≫
      rightMappingSpaceResolutionSuffixMap C z k := by
  let sigma := rightMappingSpaceCoherentSimplex C z
  let a := extractionFirst.{u} n
  let b := rightResolutionSourceVertex.{u} n k
  let c := extractionLast.{u} n
  let ha := rightMappingSpaceCoherentSimplex_first C z
  let hb := rightMappingSpaceCoherentSimplex_source_object C z k
  let hc := rightMappingSpaceCoherentSimplex_last C z
  let eab := congrArg₂ (fun A B : C => A ⟶[SSet] B) ha hb
  let ebc := congrArg₂ (fun A B : C => A ⟶[SSet] B) hb hc
  let eac := congrArg₂ (fun A B : C => A ⟶[SSet] B) ha hc
  unfold rightMappingSpaceResolutionFullMap
    rightMappingSpaceResolutionSuffixMap
  calc
    CategoryTheory.eComp SSet a b c ≫
        (sigma.map a c ≫ eqToHom eac) =
      (CategoryTheory.eComp SSet a b c ≫ sigma.map a c) ≫
        eqToHom eac := by rw [Category.assoc]
    _ = ((sigma.map a b ⊗ₘ sigma.map b c) ≫
        CategoryTheory.eComp SSet (sigma.obj a) (sigma.obj b) (sigma.obj c)) ≫
          eqToHom eac := by rw [sigma.map_comp]
    _ = (sigma.map a b ⊗ₘ sigma.map b c) ≫
        (CategoryTheory.eComp SSet (sigma.obj a) (sigma.obj b) (sigma.obj c) ≫
          eqToHom eac) := Category.assoc _ _ _
    _ = (sigma.map a b ⊗ₘ sigma.map b c) ≫
        ((eqToHom eab ⊗ₘ eqToHom ebc) ≫
          CategoryTheory.eComp SSet X X Y) := by
      rw [CoherentNervePathFiltration.eComp_eqToHom_of_obj_eq ha hb hc]
    _ = ((sigma.map a b ⊗ₘ sigma.map b c) ≫
        (eqToHom eab ⊗ₘ eqToHom ebc)) ≫
          CategoryTheory.eComp SSet X X Y := by rw [Category.assoc]
    _ = ((sigma.map a b ≫ eqToHom eab) ⊗ₘ
          (sigma.map b c ≫ eqToHom ebc)) ≫
        CategoryTheory.eComp SSet X X Y := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
    _ = ((SemiCartesianMonoidalCategory.toUnit
          (CategoryTheory.nerve (a ⟶ b)) ≫ eId SSet X) ⊗ₘ
          (sigma.map b c ≫ eqToHom ebc)) ≫
        CategoryTheory.eComp SSet X X Y := by
      rw [rightMappingSpaceResolutionPrefixMap C z k]
    _ = SemiCartesianMonoidalCategory.snd
          (CategoryTheory.nerve (a ⟶ b))
          (CategoryTheory.nerve (b ⟶ c)) ≫
        (sigma.map b c ≫ eqToHom ebc) :=
      parameterizedLeftUnit C _ _ X Y _


theorem rightMappingSpaceResolution_condition
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionFactorComposition.{u} n ≫
        rightMappingSpaceResolutionFullMap C z =
      rightResolutionFactorProjection.{u} n ≫
        Sigma.desc (rightMappingSpaceResolutionSuffixMap C z) := by
  apply Sigma.hom_ext
  intro k
  unfold rightResolutionFactorComposition rightResolutionFactorProjection
  conv_lhs => rw [← Category.assoc, Sigma.ι_desc]
  conv_rhs => rw [← Category.assoc, Sigma.ι_desc]
  conv_rhs => rw [Category.assoc, Sigma.ι_desc]
  exact rightMappingSpaceResolutionFactor_condition C z k

noncomputable def rightMappingSpaceResolutionMap
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionObject.{u} n ⟶ (X ⟶[SSet] Y) :=
  pushout.desc (rightMappingSpaceResolutionFullMap C z)
    (Sigma.desc (rightMappingSpaceResolutionSuffixMap C z))
    (rightMappingSpaceResolution_condition C z)

@[reassoc]
theorem rightMappingSpaceResolutionMap_inl
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    pushout.inl (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) ≫
      rightMappingSpaceResolutionMap C z =
    rightMappingSpaceResolutionFullMap C z := by
  exact pushout.inl_desc _ _ _

@[reassoc]
theorem rightMappingSpaceResolutionMap_inr
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    pushout.inr (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) ≫
      rightMappingSpaceResolutionMap C z =
    Sigma.desc (rightMappingSpaceResolutionSuffixMap C z) := by
  exact pushout.inr_desc _ _ _


theorem rightMappingSpaceResolutionPathMap_natural
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    {i j : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} m)}
    (i' j' : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n))
    (hi : (finalAdjoinHom f).toOrderHom.uliftMap i.as = i'.as)
    (hj : (finalAdjoinHom f).toOrderHom.uliftMap j.as = j'.as)
    (hmi : (rightMappingSpaceCoherentSimplex C
      ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)).obj i = X)
    (hmj : (rightMappingSpaceCoherentSimplex C
      ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)).obj j = Y)
    (hni : (rightMappingSpaceCoherentSimplex C z).obj i' = X)
    (hnj : (rightMappingSpaceCoherentSimplex C z).obj j' = Y) :
    rightResolutionPathMap f i' j' hi hj ≫
        ((rightMappingSpaceCoherentSimplex C z).map i' j' ≫
          eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B) hni hnj)) =
      (rightMappingSpaceCoherentSimplex C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)).map i j ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B) hmi hmj) := by
  let R := rightMappingSpace (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)
  let zm := R.map f.op z
  let sigmaM := rightMappingSpaceCoherentSimplex C zm
  let sigmaN := rightMappingSpaceCoherentSimplex C z
  let F := (finalAdjoinHom f).toOrderHom.uliftMap
  let Fi := (CategoryTheory.SimplicialThickening.functor F).obj i
  let Fj := (CategoryTheory.SimplicialThickening.functor F).obj j
  let restricted := (CategoryTheory.SimplicialNerve C).map
    (finalAdjoinHom f).op sigmaN
  let eN := congrArg₂ (fun A B : C => A ⟶[SSet] B) hni hnj
  let eM := congrArg₂ (fun A B : C => A ⟶[SSet] B) hmi hmj
  have hiObj : i' = Fi := simplicialThickening_eq_of_as_eq hi.symm
  have hjObj : j' = Fj := simplicialThickening_eq_of_as_eq hj.symm
  have hpath := rightResolutionPathMap_heq_canonical f i' j' hi hj
  have hmap : HEq (sigmaN.map i' j') (sigmaN.map Fi Fj) :=
    CoherentNervePathFiltration.enrichedFunctor_map_heq_of_obj_eq sigmaN hiObj hjObj
  have hpathMap : HEq
      (rightResolutionPathMap f i' j' hi hj ≫ sigmaN.map i' j')
      (CategoryTheory.nerveMap
          (CategoryTheory.SimplicialThickening.functorMap F i j) ≫
        sigmaN.map Fi Fj) := by
    apply CategoryTheory.heq_comp rfl
      (CoherentNervePathFiltration.nerve_thickPath_eq_of_endpoint_eq hi.symm hj.symm)
      (congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (congrArg sigmaN.obj hiObj) (congrArg sigmaN.obj hjObj)) hpath hmap
  have hrestricted : HEq
      (CategoryTheory.nerveMap
          (CategoryTheory.SimplicialThickening.functorMap F i j) ≫
        sigmaN.map Fi Fj)
      (restricted.map i j) := by
    rfl
  have hsigma := rightMappingSpaceCoherentSimplex_map C f z
  have hsigmaMap : HEq (sigmaM.map i j) (restricted.map i j) := by
    simpa only [R, zm, sigmaM, sigmaN, restricted] using
      (enrichedFunctor_map_heq_of_functor_eq hsigma i j)
  have htransportN : HEq
      (rightResolutionPathMap f i' j' hi hj ≫
        (sigmaN.map i' j' ≫ eqToHom eN))
      (rightResolutionPathMap f i' j' hi hj ≫ sigmaN.map i' j') := by
    simpa only [Category.assoc] using
      (CategoryTheory.comp_eqToHom_heq
        (rightResolutionPathMap f i' j' hi hj ≫ sigmaN.map i' j') eN)
  have htransportM : HEq
      (sigmaM.map i j)
      (sigmaM.map i j ≫ eqToHom eM) :=
    (CategoryTheory.comp_eqToHom_heq (sigmaM.map i j) eM).symm
  exact eq_of_heq <|
    htransportN.trans <| hpathMap.trans <| hrestricted.trans <|
      hsigmaMap.symm.trans htransportM


theorem rightMappingSpaceResolutionFullMap_natural
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionFullPathMap.{u} f ≫
        rightMappingSpaceResolutionSuffixMap C z (f.toOrderHom 0) =
      rightMappingSpaceResolutionFullMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) := by
  exact rightMappingSpaceResolutionPathMap_natural C f z
    (rightResolutionSourceVertex n (f.toOrderHom 0))
    (extractionLast n)
    (finalAdjoinOrderHom_first f)
    (finalAdjoinOrderHom_last f)
    (rightMappingSpaceCoherentSimplex_first C _)
    (rightMappingSpaceCoherentSimplex_last C _)
    (rightMappingSpaceCoherentSimplex_source_object C z (f.toOrderHom 0))
    (rightMappingSpaceCoherentSimplex_last C z)

theorem rightMappingSpaceResolutionSuffixMap_natural
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (k : Fin (m + 1)) :
    rightResolutionSuffixPathMap.{u} f k ≫
        rightMappingSpaceResolutionSuffixMap C z (f.toOrderHom k) =
      rightMappingSpaceResolutionSuffixMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) k := by
  exact rightMappingSpaceResolutionPathMap_natural C f z
    (rightResolutionSourceVertex n (f.toOrderHom k))
    (extractionLast n)
    (finalAdjoinOrderHom_sourceVertex f k)
    (finalAdjoinOrderHom_last f)
    (rightMappingSpaceCoherentSimplex_source_object C _ k)
    (rightMappingSpaceCoherentSimplex_last C _)
    (rightMappingSpaceCoherentSimplex_source_object C z (f.toOrderHom k))
    (rightMappingSpaceCoherentSimplex_last C z)


theorem rightResolutionFullToObject_resolutionMap
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionFullToObject.{u} f ≫
        rightMappingSpaceResolutionMap C z =
      rightMappingSpaceResolutionFullMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) := by
  let iN := Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom 0)
  have hsigma :
      iN ≫ Sigma.desc (rightMappingSpaceResolutionSuffixMap C z) =
        rightMappingSpaceResolutionSuffixMap C z (f.toOrderHom 0) := by
    unfold iN
    rw [Sigma.ι_desc]
  unfold rightResolutionFullToObject
  calc
    (rightResolutionFullPathMap f ≫ iN ≫
        pushout.inr (rightResolutionFactorComposition.{u} n)
          (rightResolutionFactorProjection.{u} n)) ≫
        rightMappingSpaceResolutionMap C z =
      (rightResolutionFullPathMap f ≫ iN) ≫
        Sigma.desc (rightMappingSpaceResolutionSuffixMap C z) := by
      simp only [Category.assoc, rightMappingSpaceResolutionMap_inr]
    _ = rightResolutionFullPathMap f ≫
        (iN ≫ Sigma.desc (rightMappingSpaceResolutionSuffixMap C z)) :=
      Category.assoc _ _ _
    _ = rightResolutionFullPathMap f ≫
        rightMappingSpaceResolutionSuffixMap C z (f.toOrderHom 0) := by rw [hsigma]
    _ = _ := rightMappingSpaceResolutionFullMap_natural C f z

theorem rightResolutionSuffixesToObject_resolutionMap
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionSuffixesToObject.{u} f ≫
        rightMappingSpaceResolutionMap C z =
      Sigma.desc (rightMappingSpaceResolutionSuffixMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)) := by
  apply Sigma.hom_ext
  intro k
  let iM := Sigma.ι (rightResolutionSuffix.{u} m) k
  let iN := Sigma.ι (rightResolutionSuffix.{u} n) (f.toOrderHom k)
  have hf := rightResolutionSuffixesToObject_component f k
  have hsigma :
      iN ≫ Sigma.desc (rightMappingSpaceResolutionSuffixMap C z) =
        rightMappingSpaceResolutionSuffixMap C z (f.toOrderHom k) := by
    unfold iN
    rw [Sigma.ι_desc]
  have hsigmaTarget :
      iM ≫ Sigma.desc (rightMappingSpaceResolutionSuffixMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)) =
        rightMappingSpaceResolutionSuffixMap C
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) k := by
    unfold iM
    rw [Sigma.ι_desc]
  calc
    iM ≫ (rightResolutionSuffixesToObject f ≫
        rightMappingSpaceResolutionMap C z) =
      (iM ≫ rightResolutionSuffixesToObject f) ≫
        rightMappingSpaceResolutionMap C z := by rw [Category.assoc]
    _ = (rightResolutionSuffixPathMap f k ≫ iN ≫
          pushout.inr (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n)) ≫
        rightMappingSpaceResolutionMap C z := by rw [hf]
    _ = (rightResolutionSuffixPathMap f k ≫ iN) ≫
        Sigma.desc (rightMappingSpaceResolutionSuffixMap C z) := by
      simp only [Category.assoc, rightMappingSpaceResolutionMap_inr]
    _ = rightResolutionSuffixPathMap f k ≫
        (iN ≫ Sigma.desc (rightMappingSpaceResolutionSuffixMap C z)) :=
      Category.assoc _ _ _
    _ = rightResolutionSuffixPathMap f k ≫
        rightMappingSpaceResolutionSuffixMap C z (f.toOrderHom k) := by rw [hsigma]
    _ = rightMappingSpaceResolutionSuffixMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) k :=
      rightMappingSpaceResolutionSuffixMap_natural C f z k
    _ = iM ≫ Sigma.desc (rightMappingSpaceResolutionSuffixMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z)) :=
      hsigmaTarget.symm

theorem rightMappingSpaceResolutionPushoutMap_natural
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionPushoutMap.{u} f ≫ rightMappingSpaceResolutionMap C z =
      rightMappingSpaceResolutionMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) := by
  apply pushout.hom_ext
  · conv_lhs => rw [← Category.assoc, rightResolutionPushoutMap_inl]
    rw [rightMappingSpaceResolutionMap_inl]
    exact rightResolutionFullToObject_resolutionMap C f z
  · conv_lhs => rw [← Category.assoc, rightResolutionPushoutMap_inr]
    rw [rightMappingSpaceResolutionMap_inr]
    exact rightResolutionSuffixesToObject_resolutionMap C f z

theorem rightMappingSpaceResolutionMap_natural
    {m n : ℕ} {X Y : C}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionMap.{u} f ≫ rightMappingSpaceResolutionMap C z =
      rightMappingSpaceResolutionMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f.op z) := by
  unfold rightResolutionMap rightResolutionObject
  exact rightMappingSpaceResolutionPushoutMap_natural C f z


noncomputable def rightMappingSpaceResolutionComparison {X Y : C} :
    rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y) ⟶
      generalizedSingular rightResolutionCosimplicial (X ⟶[SSet] Y) where
  app U := by
    rcases U with ⟨⟨n⟩⟩
    exact ↾fun z => rightMappingSpaceResolutionMap C z
  naturality U V f := by
    rcases U with ⟨⟨m⟩⟩
    rcases V with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro z
    change rightMappingSpaceResolutionMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f z) =
      rightResolutionMap f.unop ≫ rightMappingSpaceResolutionMap C z
    exact (rightMappingSpaceResolutionMap_natural C f.unop z).symm


theorem coherentArrowRightConeSimplex_source_object
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    (coherentArrowRightConeSimplex C h).obj
        (rightResolutionSourceVertex n k) = X := by
  change coherentArrowObject C X Y (rightConeIntervalSimplex n)
      (rightResolutionSourceVertex n k) = X
  exact coherentArrowObject_eq_left C X Y _ _
    (rightResolutionSourceVertex_interval_zero n k)


theorem coherentArrowRightConeSimplex_first_object
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (coherentArrowRightConeSimplex C h).obj (extractionFirst n) = X := by
  change coherentArrowObject C X Y (rightConeIntervalSimplex n)
      (extractionFirst n) = X
  exact coherentArrowObject_eq_left C X Y (rightConeIntervalSimplex n)
    (extractionFirst.{u} n) rfl

theorem coherentArrowRightConeSimplex_last_object
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (coherentArrowRightConeSimplex C h).obj (extractionLast n) = Y := by
  change coherentArrowObject C X Y (rightConeIntervalSimplex n)
      (extractionLast n) = Y
  apply coherentArrowObject_eq_right C X Y
  change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
  simp [finalStepOrderHom]

theorem coherentArrowRightConeResolutionSuffixMap
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    (coherentArrowRightConeSimplex C h).map
        (rightResolutionSourceVertex n k) (extractionLast n) ≫
      eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (coherentArrowRightConeSimplex_source_object C h k)
        (coherentArrowRightConeSimplex_last_object C h)) =
      rightResolutionSuffixCoordinate.{u} n k ≫ SSet.yonedaEquiv.symm h := by
  let h' := (X ⟶[SSet] Y).map (rightConeProjection n).op h
  let i := rightResolutionSourceVertex.{u} n k
  let j := extractionLast.{u} n
  have hi : intervalValue (rightConeIntervalSimplex n) i.as = 0 :=
    rightResolutionSourceVertex_interval_zero n k
  have hj : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0 := by
    change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
    simp [finalStepOrderHom]
  let e1 := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) i hi)
    (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) j hj)
  let e2 := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (coherentArrowRightConeSimplex_source_object C h k)
    (coherentArrowRightConeSimplex_last_object C h)
  have he : e1.trans e2 = (rfl : (X ⟶[SSet] Y) = (X ⟶[SSet] Y)) :=
    Subsingleton.elim _ _
  change coherentArrowMap C h' (rightConeIntervalSimplex n) i j ≫
      eqToHom e2 = _
  rw [coherentArrowMap_left_right C h' (rightConeIntervalSimplex n) i j hi hj]
  change ((lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
      SSet.yonedaEquiv.symm h') ≫ eqToHom e1) ≫ eqToHom e2 = _
  calc
    _ = (lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        SSet.yonedaEquiv.symm h') ≫ (eqToHom e1 ≫ eqToHom e2) :=
      Category.assoc _ _ _
    _ = (lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        SSet.yonedaEquiv.symm h') ≫ eqToHom (e1.trans e2) := by
      rw [eqToHom_trans]
    _ = lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        SSet.yonedaEquiv.symm h' := by
      rw [he, eqToHom_refl, Category.comp_id]
    _ = lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        (SSet.stdSimplex.map (rightConeProjection n) ≫
          SSet.yonedaEquiv.symm h) := by
      rw [coherentHom_yoneda_map C (rightConeProjection n).op h]
      simp only [Quiver.Hom.unop_op]
    _ = rightResolutionSuffixCoordinate n k ≫ SSet.yonedaEquiv.symm h := by
      unfold rightResolutionSuffixCoordinate rightConeCoordinateSimplexMap
      rw [Category.assoc]


theorem coherentArrowRightConeResolutionFullMap
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    (coherentArrowRightConeSimplex C h).map
        (extractionFirst n) (extractionLast n) ≫
      eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (coherentArrowRightConeSimplex_first_object C h)
        (coherentArrowRightConeSimplex_last_object C h)) =
      rightResolutionFullCoordinate.{u} n ≫ SSet.yonedaEquiv.symm h := by
  let h' := (X ⟶[SSet] Y).map (rightConeProjection n).op h
  let i := extractionFirst.{u} n
  let j := extractionLast.{u} n
  have hi : intervalValue (rightConeIntervalSimplex n) i.as = 0 := rfl
  have hj : intervalValue (rightConeIntervalSimplex n) j.as ≠ 0 := by
    change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
    simp [finalStepOrderHom]
  let e1 := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) i hi)
    (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) j hj)
  let e2 := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (coherentArrowRightConeSimplex_first_object C h)
    (coherentArrowRightConeSimplex_last_object C h)
  have he : e1.trans e2 = (rfl : (X ⟶[SSet] Y) = (X ⟶[SSet] Y)) :=
    Subsingleton.elim _ _
  change coherentArrowMap C h' (rightConeIntervalSimplex n) i j ≫
      eqToHom e2 = _
  rw [coherentArrowMap_left_right C h' (rightConeIntervalSimplex n) i j hi hj]
  change ((lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
      SSet.yonedaEquiv.symm h') ≫ eqToHom e1) ≫ eqToHom e2 = _
  calc
    _ = (lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        SSet.yonedaEquiv.symm h') ≫ (eqToHom e1 ≫ eqToHom e2) :=
      Category.assoc _ _ _
    _ = (lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        SSet.yonedaEquiv.symm h') ≫ eqToHom (e1.trans e2) := by
      rw [eqToHom_trans]
    _ = lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        SSet.yonedaEquiv.symm h' := by
      rw [he, eqToHom_refl, Category.comp_id]
    _ = lastZeroSimplexMap (rightConeIntervalSimplex n) i j hi ≫
        (SSet.stdSimplex.map (rightConeProjection n) ≫
          SSet.yonedaEquiv.symm h) := by
      rw [coherentHom_yoneda_map C (rightConeProjection n).op h]
      simp only [Quiver.Hom.unop_op]
    _ = rightResolutionFullCoordinate n ≫ SSet.yonedaEquiv.symm h := by
      unfold rightResolutionFullCoordinate rightConeCoordinateSimplexMap
      rw [Category.assoc]

theorem rightMappingSpaceResolutionSuffixMap_forward
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    rightMappingSpaceResolutionSuffixMap C
        ((coherentArrowRightMappingSpaceMap C).app _ h) k =
      rightResolutionSuffixCoordinate.{u} n k ≫ SSet.yonedaEquiv.symm h := by
  let z := (coherentArrowRightMappingSpaceMap C).app
    (op (SimplexCategory.mk n)) h
  let sigma := rightMappingSpaceCoherentSimplex C z
  let cone := coherentArrowRightConeSimplex C h
  let eSigma := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightMappingSpaceCoherentSimplex_source_object C z k)
    (rightMappingSpaceCoherentSimplex_last C z)
  let eCone := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (coherentArrowRightConeSimplex_source_object C h k)
    (coherentArrowRightConeSimplex_last_object C h)
  have hsigma : sigma = cone := rightMappingSpaceCoherentSimplex_forward C h
  have hmap : HEq
      (sigma.map (rightResolutionSourceVertex n k) (extractionLast n))
      (cone.map (rightResolutionSourceVertex n k) (extractionLast n)) :=
    enrichedFunctor_map_heq_of_functor_eq hsigma _ _
  have htransportSigma : HEq
      (sigma.map (rightResolutionSourceVertex n k) (extractionLast n) ≫
        eqToHom eSigma)
      (sigma.map (rightResolutionSourceVertex n k) (extractionLast n)) :=
    CategoryTheory.comp_eqToHom_heq _ _
  have htransportCone : HEq
      (cone.map (rightResolutionSourceVertex n k) (extractionLast n))
      (cone.map (rightResolutionSourceVertex n k) (extractionLast n) ≫
        eqToHom eCone) :=
    (CategoryTheory.comp_eqToHom_heq _ _).symm
  unfold rightMappingSpaceResolutionSuffixMap
  exact eq_of_heq <| htransportSigma.trans <| hmap.trans <|
    htransportCone.trans <| heq_of_eq <|
      coherentArrowRightConeResolutionSuffixMap C h k

theorem rightMappingSpaceResolutionFullMap_forward
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    rightMappingSpaceResolutionFullMap C
        ((coherentArrowRightMappingSpaceMap C).app _ h) =
      rightResolutionFullCoordinate.{u} n ≫ SSet.yonedaEquiv.symm h := by
  let z := (coherentArrowRightMappingSpaceMap C).app
    (op (SimplexCategory.mk n)) h
  let sigma := rightMappingSpaceCoherentSimplex C z
  let cone := coherentArrowRightConeSimplex C h
  let eSigma := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightMappingSpaceCoherentSimplex_first C z)
    (rightMappingSpaceCoherentSimplex_last C z)
  let eCone := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (coherentArrowRightConeSimplex_first_object C h)
    (coherentArrowRightConeSimplex_last_object C h)
  have hsigma : sigma = cone := rightMappingSpaceCoherentSimplex_forward C h
  have hmap : HEq (sigma.map (extractionFirst n) (extractionLast n))
      (cone.map (extractionFirst n) (extractionLast n)) :=
    enrichedFunctor_map_heq_of_functor_eq hsigma _ _
  have htransportSigma : HEq
      (sigma.map (extractionFirst n) (extractionLast n) ≫ eqToHom eSigma)
      (sigma.map (extractionFirst n) (extractionLast n)) :=
    CategoryTheory.comp_eqToHom_heq _ _
  have htransportCone : HEq
      (cone.map (extractionFirst n) (extractionLast n))
      (cone.map (extractionFirst n) (extractionLast n) ≫ eqToHom eCone) :=
    (CategoryTheory.comp_eqToHom_heq _ _).symm
  unfold rightMappingSpaceResolutionFullMap
  exact eq_of_heq <| htransportSigma.trans <| hmap.trans <|
    htransportCone.trans <| heq_of_eq <|
      coherentArrowRightConeResolutionFullMap C h


theorem rightMappingSpaceResolutionMap_forward
    {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    rightMappingSpaceResolutionMap C
        ((coherentArrowRightMappingSpaceMap C).app _ h) =
      rightResolutionCoordinate.{u} n ≫ SSet.yonedaEquiv.symm h := by
  apply pushout.hom_ext
  · rw [rightMappingSpaceResolutionMap_inl]
    calc
      rightMappingSpaceResolutionFullMap C
          ((coherentArrowRightMappingSpaceMap C).app _ h) =
        rightResolutionFullCoordinate n ≫ SSet.yonedaEquiv.symm h :=
          rightMappingSpaceResolutionFullMap_forward C h
      _ = (pushout.inl (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) ≫
          rightResolutionCoordinate n) ≫ SSet.yonedaEquiv.symm h := by
            rw [rightResolution_inl_coordinate]
      _ = pushout.inl (rightResolutionFactorComposition.{u} n)
            (rightResolutionFactorProjection.{u} n) ≫
          (rightResolutionCoordinate n ≫ SSet.yonedaEquiv.symm h) :=
        Category.assoc _ _ _
  · rw [rightMappingSpaceResolutionMap_inr]
    apply Sigma.hom_ext
    intro k
    rw [Sigma.ι_desc]
    let iK := Sigma.ι (rightResolutionSuffix.{u} n) k
    let inrN := pushout.inr
      (rightResolutionFactorComposition.{u} n)
      (rightResolutionFactorProjection.{u} n)
    have hsigma :
        iK ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} n) =
          rightResolutionSuffixCoordinate.{u} n k := by
      unfold iK
      rw [Sigma.ι_desc]
    have hinr :
        inrN ≫ rightResolutionCoordinate.{u} n =
          Sigma.desc (rightResolutionSuffixCoordinate.{u} n) := by
      exact rightResolution_inr_coordinate n
    calc
      rightMappingSpaceResolutionSuffixMap C
          ((coherentArrowRightMappingSpaceMap C).app _ h) k =
        rightResolutionSuffixCoordinate n k ≫ SSet.yonedaEquiv.symm h :=
          rightMappingSpaceResolutionSuffixMap_forward C h k
      _ = (iK ≫ Sigma.desc (rightResolutionSuffixCoordinate.{u} n)) ≫
          SSet.yonedaEquiv.symm h := by rw [hsigma]
      _ = iK ≫ (Sigma.desc (rightResolutionSuffixCoordinate.{u} n) ≫
          SSet.yonedaEquiv.symm h) := Category.assoc _ _ _
      _ = iK ≫ ((inrN ≫ rightResolutionCoordinate n) ≫
          SSet.yonedaEquiv.symm h) := by rw [hinr]
      _ = (iK ≫ inrN) ≫
          (rightResolutionCoordinate n ≫ SSet.yonedaEquiv.symm h) := by
        simp only [Category.assoc]

theorem coherentArrowRightMappingSpaceMap_resolutionComparison {X Y : C} :
    coherentArrowRightMappingSpaceMap C ≫
        rightMappingSpaceResolutionComparison C =
      rightResolutionSingularComparison (X ⟶[SSet] Y) := by
  apply NatTrans.ext
  funext U
  rcases U with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro h
  change rightMappingSpaceResolutionMap C
      ((coherentArrowRightMappingSpaceMap C).app _ h) =
    rightResolutionCoordinateNatTrans.app (SimplexCategory.mk n) ≫
      SSet.yonedaEquiv.symm h
  exact rightMappingSpaceResolutionMap_forward C h

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
