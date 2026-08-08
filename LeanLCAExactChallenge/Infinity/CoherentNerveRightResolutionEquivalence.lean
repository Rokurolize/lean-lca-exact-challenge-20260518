/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionInverse

/-! # Right mapping spaces as generalized singular complexes

The resolution presentation of a normalized right mapping simplex reconstructs the original
coherent simplex and hence the original right mapping simplex.  Together with the opposite
round trip, this identifies right mapping spaces of coherent nerves exactly with generalized
singular complexes against the right resolution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped MonoidalCategory Simplicial

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

noncomputable def rightResolutionSourceInsertMap (n : ℕ)
    (a b : Fin (n + 1)) :
    CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) a.castSucc
            (rightResolutionSourceIndex_ne_final n a)))
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) b.castSucc
            (rightResolutionSourceIndex_ne_final n b)))) ⟶
      CategoryTheory.nerve
        (rightResolutionSourceVertex.{u} n a ⟶ rightResolutionSourceVertex.{u} n b) :=
  CoherentNervePathFiltration.insertVertexPathNerveMap
    (rightResolutionFinalVertex n)
    (rightResolutionSourceIndex_ne_final n a)
    (rightResolutionSourceIndex_ne_final n b)

noncomputable def rightResolutionSourceDeleteMap (n : ℕ)
    (a b : Fin (n + 1)) :
    CategoryTheory.nerve
        (rightResolutionSourceVertex.{u} n a ⟶ rightResolutionSourceVertex.{u} n b) ⟶
      CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) a.castSucc
            (rightResolutionSourceIndex_ne_final n a)))
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) b.castSucc
            (rightResolutionSourceIndex_ne_final n b)))) :=
  CoherentNervePathFiltration.deleteVertexPathNerveMap
    (rightResolutionFinalVertex n)
    (rightResolutionSourceIndex_ne_final n a)
    (rightResolutionSourceIndex_ne_final n b)

@[reassoc (attr := simp)]
theorem rightResolutionSourceInsertDelete (n : ℕ)
    (a b : Fin (n + 1)) :
    rightResolutionSourceInsertMap.{u} n a b ≫
      rightResolutionSourceDeleteMap.{u} n a b = 𝟙 _ :=
  CoherentNervePathFiltration.insertVertexPathNerveMap_deleteVertexPathNerveMap
    (rightResolutionFinalVertex n)
    (rightResolutionSourceIndex_ne_final n a)
    (rightResolutionSourceIndex_ne_final n b)

@[reassoc (attr := simp)]
theorem rightResolutionSourceDeleteInsert (n : ℕ)
    (a b : Fin (n + 1)) :
    rightResolutionSourceDeleteMap.{u} n a b ≫
      rightResolutionSourceInsertMap.{u} n a b = 𝟙 _ := by
  apply CategoryTheory.NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  exact CategoryTheory.Functor.ext
    (h_obj := fun t => by
      apply CoherentNervePathFiltration.insert_deletePathVertex
      intro hl
      have hle := (x.obj t).le_right (ULift.up (rightResolutionFinalVertex n)) hl
      change rightResolutionFinalVertex n ≤ b.castSucc at hle
      exact (rightResolutionSourceIndex_ne_final n b)
        (le_antisymm (Fin.le_last _) hle))
    (h_map := fun _ _ _ =>
      (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _)

noncomputable def rightResolutionSourcePathIso (n : ℕ)
    (a b : Fin (n + 1)) :
    CategoryTheory.nerve
        (CoherentNervePathFiltration.Path.ThickPath
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) a.castSucc
            (rightResolutionSourceIndex_ne_final n a)))
          (ULift.up (CoherentNervePathFiltration.deleteFinVertex
            (rightResolutionFinalVertex n) b.castSucc
            (rightResolutionSourceIndex_ne_final n b)))) ≅
      CategoryTheory.nerve
        (rightResolutionSourceVertex.{u} n a ⟶ rightResolutionSourceVertex.{u} n b) where
  hom := rightResolutionSourceInsertMap n a b
  inv := rightResolutionSourceDeleteMap n a b
  hom_inv_id := rightResolutionSourceInsertDelete n a b
  inv_hom_id := rightResolutionSourceDeleteInsert n a b

/-- Every source-source Hom map of a normalized right mapping simplex is the constant identity. -/
theorem rightMappingSpaceResolutionSourceMap
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (a b : Fin (n + 1)) :
    (rightMappingSpaceCoherentSimplex C z).map
        (rightResolutionSourceVertex n a) (rightResolutionSourceVertex n b) ≫
      eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (rightMappingSpaceCoherentSimplex_source_object C z a)
        (rightMappingSpaceCoherentSimplex_source_object C z b)) =
      SemiCartesianMonoidalCategory.toUnit
          (CategoryTheory.nerve
            (rightResolutionSourceVertex.{u} n a ⟶
              rightResolutionSourceVertex.{u} n b)) ≫ eId SSet X := by
  let sigma := rightMappingSpaceCoherentSimplex C z
  let l := rightResolutionFinalVertex n
  let i := a.castSucc
  let j := b.castSucc
  let hli := rightResolutionSourceIndex_ne_final n a
  let hlj := rightResolutionSourceIndex_ne_final n b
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
  have hconst : tau.map a' b' =
      SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (a' ⟶ b')) ≫
        eId SSet X := by
    rfl
  have hins := CoherentNervePathFiltration.insertVertexPathNerveMap_comp_enrichedMap_heq
    C l hli hlj sigma
  let eXX := congrArg₂ (fun A B : C => A ⟶[SSet] B)
    (rightMappingSpaceCoherentSimplex_source_object C z a)
    (rightMappingSpaceCoherentSimplex_source_object C z b)
  have htransport : HEq
      (rightResolutionSourceInsertMap.{u} n a b ≫
        (sigma.map (rightResolutionSourceVertex n a) (rightResolutionSourceVertex n b) ≫
          eqToHom eXX))
      (rightResolutionSourceInsertMap.{u} n a b ≫
        sigma.map (rightResolutionSourceVertex n a) (rightResolutionSourceVertex n b)) := by
    simpa only [Category.assoc] using
      (CategoryTheory.comp_eqToHom_heq
        (rightResolutionSourceInsertMap.{u} n a b ≫
          sigma.map (rightResolutionSourceVertex n a) (rightResolutionSourceVertex n b)) eXX)
  have htotal : HEq
      (rightResolutionSourceInsertMap.{u} n a b ≫
        (sigma.map (rightResolutionSourceVertex n a) (rightResolutionSourceVertex n b) ≫
          eqToHom eXX))
      (SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (a' ⟶ b')) ≫
        eId SSet X) :=
    htransport.trans (hins.trans (hmapHeq.trans (heq_of_eq hconst)))
  letI : IsIso (rightResolutionSourceInsertMap.{u} n a b) :=
    (rightResolutionSourcePathIso.{u} n a b).isIso_hom
  apply (cancel_epi (rightResolutionSourceInsertMap.{u} n a b)).1
  let constExact := SemiCartesianMonoidalCategory.toUnit
    (CategoryTheory.nerve
      (rightResolutionSourceVertex.{u} n a ⟶ rightResolutionSourceVertex.{u} n b)) ≫
        eId SSet X
  have hconst' :
      rightResolutionSourceInsertMap.{u} n a b ≫ constExact =
        SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (a' ⟶ b')) ≫
          eId SSet X := by
    rw [← Category.assoc]
    congr 1
  exact eq_of_heq (htotal.trans (heq_of_eq hconst'.symm))

/-- A self-Hom map of an enriched functor, transported to a chosen object, is the enriched
identity. -/
theorem enrichedFunctor_selfMap_transport
    {J : Type u} [LinearOrder J]
    (F : CategoryTheory.EnrichedFunctor SSet
      (CategoryTheory.SimplicialThickening J) C)
    (i : CategoryTheory.SimplicialThickening J)
    {Z : C} (h : F.obj i = Z) :
    F.map i i ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B) h h) =
      SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (i ⟶ i)) ≫
        eId SSet Z := by
  letI : IsIso (eId SSet i) :=
    (CoherentNervePathFiltration.Path.thickPathSelfEIdIso i).isIso_hom
  apply (cancel_epi (eId SSet i)).1
  calc
    eId SSet i ≫
        (F.map i i ≫ eqToHom
          (congrArg₂ (fun A B : C => A ⟶[SSet] B) h h)) =
      (eId SSet i ≫ F.map i i) ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B) h h) := by
          rw [Category.assoc]
    _ = eId SSet (F.obj i) ≫
        eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B) h h) := by
          rw [F.map_id]
    _ = eId SSet Z :=
      CoherentNervePathFiltration.eId_eqToHom_of_obj_eq C h
    _ = eId SSet i ≫
        (SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (i ⟶ i)) ≫
          eId SSet Z) := by
      rw [← Category.assoc]
      have he : eId SSet i ≫
          SemiCartesianMonoidalCategory.toUnit (CategoryTheory.nerve (i ⟶ i)) =
        𝟙 (𝟙_ SSet) := SemiCartesianMonoidalCategory.toUnit_unique _ _
      rw [he, Category.id_comp]

/-- Evaluating the resolution map of a right mapping simplex on one suffix recovers its
original suffix component. -/
theorem rightResolutionSuffixEvaluation_resolutionMap
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (k : Fin (n + 1)) :
    rightResolutionSuffixEvaluation C (rightMappingSpaceResolutionMap C z) k =
      rightMappingSpaceResolutionSuffixMap C z k := by
  unfold rightResolutionSuffixEvaluation rightMappingSpaceResolutionMap
  change Sigma.ι (rightResolutionSuffix.{u} n) k ≫
      (pushout.inr (rightResolutionFactorComposition.{u} n)
        (rightResolutionFactorProjection.{u} n) ≫
        pushout.desc (rightMappingSpaceResolutionFullMap C z)
          (Sigma.desc (rightMappingSpaceResolutionSuffixMap C z))
          (rightMappingSpaceResolution_condition C z)) = _
  rw [pushout.inr_desc, Sigma.ι_desc]

/-- The coherent simplex reconstructed from the resolution presentation of a right mapping
simplex is the original normalized coherent simplex. -/
theorem rightResolutionCoherentSimplex_resolutionMap
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionCoherentSimplex C (rightMappingSpaceResolutionMap C z) =
      rightMappingSpaceCoherentSimplex C z := by
  let q := rightMappingSpaceResolutionMap C z
  let rho := rightResolutionCoherentSimplex C q
  let sigma := rightMappingSpaceCoherentSimplex C z
  have hobj : ∀ i, rho.obj i = sigma.obj i := by
    intro i
    by_cases hi : intervalValue (rightConeIntervalSimplex.{u} n) i.as = 0
    · let a := rightResolutionSourceIndexOfZero i hi
      have ei : rightResolutionSourceVertex.{u} n a = i :=
        rightResolutionSourceVertex_eq_of_zero i hi
      rw [← ei]
      exact (rightResolutionCoherentSimplex_source_object C q a).trans
        (rightMappingSpaceCoherentSimplex_source_object C z a).symm
    · have ei : extractionLast.{u} n = i :=
        rightResolutionFinalVertex_eq_of_nonzero i hi
      rw [← ei]
      exact (rightResolutionCoherentSimplex_last_object C q).trans
        (rightMappingSpaceCoherentSimplex_last C z).symm
  refine CategoryTheory.EnrichedFunctor.ext SSet hobj ?_
  intro i j
  let eObj := congrArg₂ (fun A B : C => A ⟶[SSet] B) (hobj i) (hobj j)
  have htransport : HEq (rho.map i j ≫ eqToHom eObj) (rho.map i j) :=
    CategoryTheory.comp_eqToHom_heq _ _
  by_cases hi : intervalValue (rightConeIntervalSimplex.{u} n) i.as = 0
  · by_cases hj : intervalValue (rightConeIntervalSimplex.{u} n) j.as = 0
    · let a := rightResolutionSourceIndexOfZero i hi
      let b := rightResolutionSourceIndexOfZero j hj
      have ei : rightResolutionSourceVertex.{u} n a = i :=
        rightResolutionSourceVertex_eq_of_zero i hi
      have ej : rightResolutionSourceVertex.{u} n b = j :=
        rightResolutionSourceVertex_eq_of_zero j hj
      let ia := rightResolutionSourceVertex.{u} n a
      let jb := rightResolutionSourceVertex.{u} n b
      let hia := rightResolutionSourceVertex_interval_zero n a
      let hjb := rightResolutionSourceVertex_interval_zero n b
      let constMap := SemiCartesianMonoidalCategory.toUnit
        (CategoryTheory.nerve (ia ⟶ jb)) ≫ eId SSet X
      have hRindex : HEq (rho.map i j) (rho.map ia jb) :=
        (CoherentNervePathFiltration.enrichedFunctor_map_heq_of_obj_eq rho
          ei ej).symm
      have hReq : rho.map ia jb =
          constMap ≫ eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
            (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) ia hia)
            (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) jb hjb)) := by
        change rightResolutionCoherentMap C q ia jb = _
        exact rightResolutionCoherentMap_left_left C q ia jb hia hjb
      have hRconst : HEq (rho.map ia jb) constMap :=
        (heq_of_eq hReq).trans (CategoryTheory.comp_eqToHom_heq _ _)
      let eSigma := congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (rightMappingSpaceCoherentSimplex_source_object C z a)
        (rightMappingSpaceCoherentSimplex_source_object C z b)
      have hSeq : sigma.map ia jb ≫ eqToHom eSigma = constMap := by
        exact rightMappingSpaceResolutionSourceMap C z a b
      have hSconst : HEq (sigma.map ia jb) constMap :=
        (CategoryTheory.comp_eqToHom_heq (sigma.map ia jb) eSigma).symm.trans
          (heq_of_eq hSeq)
      have hSindex : HEq (sigma.map ia jb) (sigma.map i j) :=
        CoherentNervePathFiltration.enrichedFunctor_map_heq_of_obj_eq sigma ei ej
      exact eq_of_heq <| htransport.trans <| hRindex.trans <| hRconst.trans <|
        hSconst.symm.trans hSindex
    · let a := rightResolutionSourceIndexOfZero i hi
      have ei : rightResolutionSourceVertex.{u} n a = i :=
        rightResolutionSourceVertex_eq_of_zero i hi
      have ej : extractionLast.{u} n = j :=
        rightResolutionFinalVertex_eq_of_nonzero j hj
      let ia := rightResolutionSourceVertex.{u} n a
      let last := extractionLast.{u} n
      let hia := rightResolutionSourceVertex_interval_zero n a
      let hjl : intervalValue (rightConeIntervalSimplex.{u} n) last.as ≠ 0 := by
        change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
        simp [finalStepOrderHom]
      have hRindex : HEq (rho.map i j) (rho.map ia last) :=
        (CoherentNervePathFiltration.enrichedFunctor_map_heq_of_obj_eq rho
          ei ej).symm
      let eRho := congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (coherentArrowLeftEq C X Y (rightConeIntervalSimplex n) ia hia)
        (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) last hjl)
      have hReq₁ : rho.map ia last =
          rightResolutionCoherentLeftRightMap C q ia last hia hjl := by
        change rightResolutionCoherentMap C q ia last = _
        exact rightResolutionCoherentMap_left_right C q ia last hia hjl
      have hReq₂ :
          rightResolutionCoherentLeftRightMap C q ia last hia hjl =
            rightResolutionSourceToLastEvaluation C q a ≫ eqToHom eRho :=
        rightResolutionCoherentLeftRightMap_exact C q a hia hjl
      have hRsource : HEq (rho.map ia last)
          (rightResolutionSourceToLastEvaluation C q a) :=
        (heq_of_eq (hReq₁.trans hReq₂)).trans
          (CategoryTheory.comp_eqToHom_heq _ _)
      have hEval : rightResolutionSourceToLastEvaluation C q a =
          rightMappingSpaceResolutionSuffixMap C z a :=
        (rightResolutionPrependEvaluation_eq_suffixEvaluation C q a).trans
          (rightResolutionSuffixEvaluation_resolutionMap C z a)
      let eSigma := congrArg₂ (fun A B : C => A ⟶[SSet] B)
        (rightMappingSpaceCoherentSimplex_source_object C z a)
        (rightMappingSpaceCoherentSimplex_last C z)
      have hSdef : sigma.map ia last ≫ eqToHom eSigma =
          rightMappingSpaceResolutionSuffixMap C z a := by
        rfl
      have hSsource : HEq (sigma.map ia last)
          (rightMappingSpaceResolutionSuffixMap C z a) :=
        (CategoryTheory.comp_eqToHom_heq (sigma.map ia last) eSigma).symm.trans
          (heq_of_eq hSdef)
      have hSindex : HEq (sigma.map ia last) (sigma.map i j) :=
        CoherentNervePathFiltration.enrichedFunctor_map_heq_of_obj_eq sigma ei ej
      exact eq_of_heq <| htransport.trans <| hRindex.trans <| hRsource.trans <|
        (heq_of_eq hEval).trans <| hSsource.symm.trans hSindex
  · by_cases hj : intervalValue (rightConeIntervalSimplex.{u} n) j.as = 0
    · ext U x
      have hnot : ¬ i.as ≤ j.as := by
        intro hij
        have hm := intervalValue_mono (rightConeIntervalSimplex.{u} n) hij
        rw [Fin.eq_one_of_ne_zero _ hi, hj] at hm
        omega
      exact (hnot (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
    · have ei : extractionLast.{u} n = i :=
        rightResolutionFinalVertex_eq_of_nonzero i hi
      have ej : extractionLast.{u} n = j :=
        rightResolutionFinalVertex_eq_of_nonzero j hj
      let last := extractionLast.{u} n
      let hil : intervalValue (rightConeIntervalSimplex.{u} n) last.as ≠ 0 := by
        change finalStepOrderHom n (Fin.last (n + 1)) ≠ 0
        simp [finalStepOrderHom]
      have hRindex : HEq (rho.map i j) (rho.map last last) :=
        (CoherentNervePathFiltration.enrichedFunctor_map_heq_of_obj_eq rho
          ei ej).symm
      let constMap := SemiCartesianMonoidalCategory.toUnit
        (CategoryTheory.nerve (last ⟶ last)) ≫ eId SSet Y
      have hReq : rho.map last last =
          constMap ≫ eqToHom (congrArg₂ (fun A B : C => A ⟶[SSet] B)
            (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) last hil)
            (coherentArrowRightEq C X Y (rightConeIntervalSimplex n) last hil)) := by
        change rightResolutionCoherentMap C q last last = _
        exact rightResolutionCoherentMap_right_right C q last last hil hil
      have hRconst : HEq (rho.map last last) constMap :=
        (heq_of_eq hReq).trans (CategoryTheory.comp_eqToHom_heq _ _)
      let hSigmaLast := rightMappingSpaceCoherentSimplex_last C z
      let eSigma := congrArg₂ (fun A B : C => A ⟶[SSet] B) hSigmaLast hSigmaLast
      have hSeq : sigma.map last last ≫ eqToHom eSigma = constMap :=
        enrichedFunctor_selfMap_transport C sigma last hSigmaLast
      have hSconst : HEq (sigma.map last last) constMap :=
        (CategoryTheory.comp_eqToHom_heq (sigma.map last last) eSigma).symm.trans
          (heq_of_eq hSeq)
      have hSindex : HEq (sigma.map last last) (sigma.map i j) :=
        CoherentNervePathFiltration.enrichedFunctor_map_heq_of_obj_eq sigma ei ej
      exact eq_of_heq <| htransport.trans <| hRindex.trans <| hRconst.trans <|
        hSconst.symm.trans hSindex

/-- Normalizing an over-slice simplex to its coherent cone is injective. -/
theorem overSliceSimplexCoherentSimplex_injective
    {Q : SSet.{u}} {y : Q _⦋0⦌} {n : ℕ} :
    Function.Injective
      (overSliceSimplexCoherentSimplex (Q := Q) (y := y) (n := n)) := by
  intro z₁ z₂ h
  have hjoin : overSliceSimplexJoinMap z₁ = overSliceSimplexJoinMap z₂ := by
    unfold overSliceSimplexCoherentSimplex at h
    apply SSet.opObjEquiv.injective at h
    apply SSet.yonedaEquiv.injective at h
    apply (cancel_epi (rightConeUnderStdSimplexIso n).inv).1
    exact h
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj Q.op
  let a := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (SSet.opObjEquiv.symm y))
  let e := relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a
  let φ₁ := e (overSliceSimplexUnderMap z₁)
  let φ₂ := e (overSliceSimplexUnderMap z₂)
  have hφ : φ₁.1 = φ₂.1 := by
    apply augmentedMapToEmptyAugmentation_ext
    change overSliceSimplexJoinMap z₁ = overSliceSimplexJoinMap z₂
    exact hjoin
  have hφsub : φ₁ = φ₂ := by
    apply Subtype.ext
    exact hφ
  have hunder : overSliceSimplexUnderMap z₁ = overSliceSimplexUnderMap z₂ := by
    exact e.injective hφsub
  unfold overSliceSimplexUnderMap at hunder
  apply SSet.opObjEquiv.injective
  apply SSet.yonedaEquiv.symm.injective
  exact hunder

/-- Reconstructing from the resolution presentation of a right mapping simplex returns the
original right mapping simplex. -/
theorem rightResolutionRightMappingSimplex_resolutionMap_left
    {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    rightResolutionRightMappingSimplex C (rightMappingSpaceResolutionMap C z) = z := by
  apply SSet.yonedaEquiv.symm.injective
  unfold rightResolutionRightMappingSimplex
  rw [Equiv.symm_apply_apply]
  apply pullback.hom_ext
  · unfold rightResolutionRightMappingMap
    rw [pullback.lift_fst]
    change rightResolutionOverSliceMap C (rightMappingSpaceResolutionMap C z) =
      SSet.yonedaEquiv.symm z ≫
        pullback.fst
          (overSliceProjection (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C Y))
          (endpointVertex (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X))
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    unfold rightResolutionOverSliceMap
    rw [Equiv.apply_symm_apply]
    apply overSliceSimplexCoherentSimplex_injective
    rw [rightResolutionOverSliceSimplex_coherent_forward]
    simp only [Equiv.apply_symm_apply]
    exact rightResolutionCoherentSimplex_resolutionMap C z
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Degreewise resolution evaluation is injective on right mapping-space simplices. -/
theorem rightMappingSpaceResolutionMap_injective
    {n : ℕ} {X Y : C} :
    Function.Injective (fun z :
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
          (op (SimplexCategory.mk n)) =>
      rightMappingSpaceResolutionMap C z) := by
  intro z₁ z₂ h
  change rightMappingSpaceResolutionMap C z₁ =
    rightMappingSpaceResolutionMap C z₂ at h
  calc
    z₁ = rightResolutionRightMappingSimplex C
        (rightMappingSpaceResolutionMap C z₁) :=
      (rightResolutionRightMappingSimplex_resolutionMap_left C z₁).symm
    _ = rightResolutionRightMappingSimplex C
        (rightMappingSpaceResolutionMap C z₂) := congrArg _ h
    _ = z₂ := rightResolutionRightMappingSimplex_resolutionMap_left C z₂

/-- The inverse simplicial comparison, reconstructed degreewise from maps out of the right
resolution. -/
noncomputable def rightMappingSpaceResolutionComparisonInverse {X Y : C} :
    generalizedSingular rightResolutionCosimplicial (X ⟶[SSet] Y) ⟶
      rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y) where
  app U := by
    rcases U with ⟨⟨n⟩⟩
    exact ↾fun q => rightResolutionRightMappingSimplex C q
  naturality U V f := by
    rcases U with ⟨⟨m⟩⟩
    rcases V with ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro q
    change (rightResolutionObject.{u} m ⟶ (X ⟶[SSet] Y)) at q
    change rightResolutionRightMappingSimplex C
        (rightResolutionMap f.unop ≫ q) =
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f
        (rightResolutionRightMappingSimplex C q)
    apply rightMappingSpaceResolutionMap_injective C
    change rightMappingSpaceResolutionMap C
        (rightResolutionRightMappingSimplex C (rightResolutionMap f.unop ≫ q)) =
      rightMappingSpaceResolutionMap C
        ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f
            (rightResolutionRightMappingSimplex C q))
    rw [rightResolutionRightMappingSimplex_resolutionMap]
    calc
      rightResolutionMap f.unop ≫ q =
          rightResolutionMap f.unop ≫
            rightMappingSpaceResolutionMap C
              (rightResolutionRightMappingSimplex C q) := by
        rw [rightResolutionRightMappingSimplex_resolutionMap]
      _ = rightMappingSpaceResolutionMap C
          ((rightMappingSpace (CategoryTheory.SimplicialNerve C)
            (coherentNerveVertex C X) (coherentNerveVertex C Y)).map f
              (rightResolutionRightMappingSimplex C q)) := by
        simpa only [Quiver.Hom.op_unop] using
          (rightMappingSpaceResolutionMap_natural C f.unop
            (rightResolutionRightMappingSimplex C q))

@[reassoc (attr := simp)]
theorem rightMappingSpaceResolutionComparison_comp_inverse {X Y : C} :
    rightMappingSpaceResolutionComparison C ≫
        rightMappingSpaceResolutionComparisonInverse C =
      𝟙 (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)) := by
  apply NatTrans.ext
  funext U
  rcases U with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  exact rightResolutionRightMappingSimplex_resolutionMap_left C z

@[reassoc (attr := simp)]
theorem rightMappingSpaceResolutionComparison_inverse_comp {X Y : C} :
    rightMappingSpaceResolutionComparisonInverse C ≫
        rightMappingSpaceResolutionComparison C =
      𝟙 (generalizedSingular rightResolutionCosimplicial (X ⟶[SSet] Y)) := by
  apply NatTrans.ext
  funext U
  rcases U with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro q
  exact rightResolutionRightMappingSimplex_resolutionMap C q

/-- The right mapping space of the coherent nerve is exactly the generalized singular complex
of the enriched Hom against the right resolution. -/
noncomputable def rightMappingSpaceResolutionIso {X Y : C} :
    rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y) ≅
      generalizedSingular rightResolutionCosimplicial (X ⟶[SSet] Y) where
  hom := rightMappingSpaceResolutionComparison C
  inv := rightMappingSpaceResolutionComparisonInverse C
  hom_inv_id := rightMappingSpaceResolutionComparison_comp_inverse C
  inv_hom_id := rightMappingSpaceResolutionComparison_inverse_comp C

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
