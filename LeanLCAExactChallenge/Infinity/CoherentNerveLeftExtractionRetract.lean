/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveExtractionRetract
import LeanLCAExactChallenge.Infinity.CoherentNerveRightMappingComparison
import LeanLCAExactChallenge.Infinity.CoherentNerveLeftMappingComparison
import LeanLCAExactChallenge.Infinity.CoherentNerveKanExtension
import LeanLCAExactChallenge.Infinity.CoherentNerveHomotopyInverse
import LeanLCAExactChallenge.Infinity.InnerAnodyneMapping
import LeanLCAExactChallenge.Infinity.SimplicialOppositeHorns
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

/-! # Left-cone extraction retract and Kan-enriched mapping-space comparisons

This module constructs the dual left-cone extraction retract on the first-to-last thick-path
category: selecting the reversed first nonzero vertex retracts the path category onto
`CoherentOrdinal n` with a canonical closure natural transformation `𝟭 _ ⟶ r ⋙ i`, yielding a
bicategorical equivalence on functor quasicategories for every Kan target `Q`.

It then advances the coherent-nerve mapping-space comparison for Kan-enriched simplicial
categories `C`:
- packaging `coherentArrowRightMappingSpaceMap C` and `coherentArrowLeftMappingSpaceMap C`
  as morphisms of Kan complexes (and objects of `SSet.QCat`),
- proving that any anodyne map between Kan complexes has a strict retraction and upgrades
  to a bicategorical equivalence (homotopy equivalence) via `CoherentNerveKanExtension`,
- proving strict bijectivity of `coherentArrowRightMappingSpaceMap C` at dimensions `0` and
  `1` (and of `coherentArrowLeftMappingSpaceMap C` at dimension `0`) via the path-nerve
  identifications in `CoherentNerveHomotopyInverse`.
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

/-! ## Dual left-cone extraction retract -/

/-- Initial vertex of the left-cone extraction prism. -/
abbrev leftExtractionFirst (n : ℕ) :
    CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n) :=
  extractionFirst.{u} n

/-- Final vertex of the left-cone extraction prism. -/
abbrev leftExtractionLast (n : ℕ) :
    CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} n) :=
  extractionLast.{u} n

/-- The final vertex of the left-cone extraction prism is nonzero. -/
theorem leftExtractionLast_ne_zero (n : ℕ) :
    (leftExtractionLast.{u} n).as.down ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [leftExtractionLast, extractionLast] at hv

/-- The reversed source coordinate selected by the first nonzero vertex of a left-cone
extraction path. -/
def leftExtractionFirstOneCoordinate (n : ℕ)
    (P : leftExtractionFirst.{u} n ⟶ leftExtractionLast.{u} n) : Fin (n + 1) :=
  (leftConeCoordinate (leftExtractionLast_ne_zero.{u} n) P).down

/-- The canonical increasing left-extraction path attached to one source coordinate. -/
def leftExtractionPathFunctor (n : ℕ) :
    CoherentOrdinal.{u} n ⥤ (leftExtractionFirst.{u} n ⟶ leftExtractionLast.{u} n) where
  obj a := leftExtractionPath.{u} a.down
  map {a b} f :=
    ⟨⟨⟨(leftExtractionPathChain.{u} n).monotone'
      (show a.down ≤ b.down by simpa using (leOfHom f))⟩⟩⟩
  map_id a :=
    (CoherentNervePathFiltration.Path.thickPathHomSubsingleton
      (leftExtractionPath.{u} a.down) (leftExtractionPath a.down)).elim _ _
  map_comp f g :=
    (CoherentNervePathFiltration.Path.thickPathHomSubsingleton
      (leftExtractionPath.{u} _) (leftExtractionPath _)).elim _ _

/-- Select the reversed first-nonzero coordinate functorially along path inclusions. -/
def leftExtractionCoordinateFunctor (n : ℕ) :
    (leftExtractionFirst.{u} n ⟶ leftExtractionLast.{u} n) ⥤ CoherentOrdinal.{u} n :=
  leftConeCoordinateFunctor
    (leftExtractionFirst.{u} n) (leftExtractionLast.{u} n)
    (leftExtractionLast_ne_zero.{u} n)

/-- Canonical left extraction followed by reversed first-nonzero selection is strictly the
identity on source coordinates. -/
theorem leftExtractionPathFunctor_comp_coordinateFunctor (n : ℕ) :
    leftExtractionPathFunctor.{u} n ⋙ leftExtractionCoordinateFunctor.{u} n =
      𝟭 (CoherentOrdinal.{u} n) := by
  exact CategoryTheory.Functor.ext
    (h_obj := fun a ↦ by
      apply ULift.ext
      apply Fin.ext
      change (leftConeCoordinate (leftExtractionLast_ne_zero.{u} n)
        (leftExtractionPath.{u} a.down)).down.val = a.down.val
      have hval :
          (leftConeFirstOne (i := leftExtractionFirst.{u} n) (j := leftExtractionLast.{u} n)
            (leftExtractionLast_ne_zero.{u} n) (leftExtractionPath.{u} a.down)).down.val =
          a.down.rev.succ.val :=
        congrArg (fun z : CoherentOrdinal.{u} (n + 1) ↦ z.down.val)
          (leftConeFirstOne_leftExtractionPath a.down)
      change ((leftConeFirstOne (i := leftExtractionFirst.{u} n) (j := leftExtractionLast.{u} n)
        (leftExtractionLast_ne_zero.{u} n) (leftExtractionPath.{u} a.down)).down.pred _).rev.val =
          a.down.val
      rw [Fin.val_rev, Fin.val_pred, hval, Fin.val_succ, Fin.val_rev]
      omega)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)

/-- Every left-cone extraction path is included in the canonical left-extraction path
generated by its reversed first-nonzero coordinate. -/
theorem leftExtractionPath_le_canonical (n : ℕ)
    (P : leftExtractionFirst.{u} n ⟶ leftExtractionLast.{u} n) :
    P.I ⊆ (leftExtractionPath.{u} (leftExtractionFirstOneCoordinate n P)).I := by
  intro k hk
  by_cases hkZero : k.down = 0
  · exact Or.inl hkZero
  · apply Or.inr
    have hle : leftConeFirstOne (leftExtractionLast_ne_zero.{u} n) P ≤ k := by
      apply Finset.min'_le
      simp only [leftConeOneVertices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hk, hkZero⟩
    have heq : (leftExtractionFirstOneCoordinate n P).rev.succ =
        (leftConeFirstOne (leftExtractionLast_ne_zero.{u} n) P).down := by
      dsimp [leftExtractionFirstOneCoordinate, leftConeCoordinate]
      rw [Fin.rev_rev, Fin.succ_pred]
    rw [heq]
    exact hle

/-- The identity path functor maps naturally into the canonical left-extraction closure. -/
def leftExtractionPathClosureNatTrans (n : ℕ) :
    𝟭 (leftExtractionFirst.{u} n ⟶ leftExtractionLast.{u} n) ⟶
      leftExtractionCoordinateFunctor.{u} n ⋙ leftExtractionPathFunctor.{u} n where
  app P := ⟨⟨⟨leftExtractionPath_le_canonical n P⟩⟩⟩
  naturality {_ _} _ :=
    (CoherentNervePathFiltration.Path.thickPathHomSubsingleton _ _).elim _ _

/-- Restriction along the canonical left-extraction paths is an adjoint equivalence of
functor quasicategories with every Kan target. -/
noncomputable def leftExtractionPathPrecompBicategoricalEquivalence
    (n : ℕ) (Q : SSet.{u}) [SSet.KanComplex Q] :
    Bicategory.Equivalence
      (internalHomQCat
        (CategoryTheory.nerve
          (leftExtractionFirst.{u} n ⟶ leftExtractionLast.{u} n)) Q inferInstance)
      (internalHomQCat
        (CategoryTheory.nerve (CoherentOrdinal.{u} n)) Q inferInstance) :=
  internalHomPrecompBicategoricalEquivalenceOfRetractNatTrans
    (leftExtractionPathFunctor.{u} n) (leftExtractionCoordinateFunctor.{u} n)
    (leftExtractionPathFunctor_comp_coordinateFunctor.{u} n)
    (leftExtractionPathClosureNatTrans.{u} n) Q

/-- Restriction along the canonical right-cone extraction paths is a bicategorical
equivalence of functor quasicategories for every Kan target. -/
theorem extractionPathPrecomp_isBicategoricalEquivalence
    (n : ℕ) (Q : SSet.{u}) [SSet.KanComplex Q] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (CategoryTheory.nerveMap (extractionPathFunctor.{u} n)) Q) :
        internalHomQCat
          (CategoryTheory.nerve
            (extractionFirst.{u} n ⟶ extractionLast.{u} n)) Q inferInstance ⟶
        internalHomQCat
          (CategoryTheory.nerve (CoherentOrdinal.{u} n)) Q inferInstance) :=
  ⟨extractionPathPrecompBicategoricalEquivalence n Q, rfl⟩

/-- Restriction along the canonical left-cone extraction paths is a bicategorical
equivalence of functor quasicategories for every Kan target. -/
theorem leftExtractionPathPrecomp_isBicategoricalEquivalence
    (n : ℕ) (Q : SSet.{u}) [SSet.KanComplex Q] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (CategoryTheory.nerveMap (leftExtractionPathFunctor.{u} n)) Q) :
        internalHomQCat
          (CategoryTheory.nerve
            (leftExtractionFirst.{u} n ⟶ leftExtractionLast.{u} n)) Q inferInstance ⟶
        internalHomQCat
          (CategoryTheory.nerve (CoherentOrdinal.{u} n)) Q inferInstance) :=
  ⟨leftExtractionPathPrecompBicategoricalEquivalence n Q, rfl⟩

/-! ## Kan-complex and QCat packaging for Kan-enriched simplicial categories -/

section KanEnriched

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
variable [∀ A B : C, SSet.KanComplex (A ⟶[SSet] B)]

/-- The coherent nerve of a Kan-enriched simplicial category is a quasicategory. -/
noncomputable instance coherentNerve_quasicategory :
    SSet.Quasicategory (CategoryTheory.SimplicialNerve C) :=
  CoherentNervePathFiltration.simplicialNerve_quasicategory C

/-- The enriched Hom object viewed as an object of `SSet.QCat`. -/
noncomputable def coherentHomQCat (X Y : C) : SSet.QCat.{u} :=
  ⟨X ⟶[SSet] Y, inferInstance⟩

/-- The opposite enriched Hom object viewed as an object of `SSet.QCat`. -/
noncomputable def coherentHomOpQCat (X Y : C) : SSet.QCat.{u} :=
  ⟨(X ⟶[SSet] Y).op, inferInstance⟩

/-- The right mapping space of `SimplicialNerve C` viewed as an object of `SSet.QCat`. -/
noncomputable def coherentRightMappingSpaceQCat (X Y : C) : SSet.QCat.{u} :=
  ⟨
    (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)),
    inferInstance⟩

/-- The left mapping space of `SimplicialNerve C` viewed as an object of `SSet.QCat`. -/
noncomputable def coherentLeftMappingSpaceQCat (X Y : C) : SSet.QCat.{u} :=
  ⟨
    (leftMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)),
    inferInstance⟩

/-- The right mapping-space comparison as a morphism in `SSet.QCat`. -/
noncomputable def coherentArrowRightMappingSpaceQCatMap (X Y : C) :
    coherentHomQCat C X Y ⟶ coherentRightMappingSpaceQCat C X Y :=
  ObjectProperty.homMk (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y))

/-- The left mapping-space comparison as a morphism in `SSet.QCat`. -/
noncomputable def coherentArrowLeftMappingSpaceQCatMap (X Y : C) :
    coherentHomOpQCat C X Y ⟶ coherentLeftMappingSpaceQCat C X Y :=
  ObjectProperty.homMk (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y))

end KanEnriched

/-! ## Retraction and homotopy-equivalence step for anodyne maps between Kan complexes -/

/-- Any anodyne extension out of a Kan complex has a strict simplicial retraction. -/
theorem exists_retraction_of_anodyne_of_kan
    {A B : SSet.{u}} {i : A ⟶ B} [SSet.KanComplex A]
    (hi : SSet.anodyneExtensions i) :
    ∃ r : B ⟶ A, i ≫ r = 𝟙 A :=
  CoherentNervePathFiltration.exists_extension_of_anodyne_of_kan hi (𝟙 A)

open SSet.modelCategoryQuillen in
/-- Precomposition along any anodyne extension into a Kan complex has the right lifting
property against every monomorphism. -/
theorem pre_anodyne_mem_monomorphisms_rlp
    {A B Q : SSet.{u}} {i : A ⟶ B} [SSet.KanComplex Q]
    (hi : SSet.anodyneExtensions i) :
    (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Q) := by
  intro K L j hj
  have : Mono j := (monomorphisms.iff j).1 hj
  rw [← Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
    (Limits.terminalIsTerminal : IsTerminal (⊤_ SSet.{u}))]
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hbox : SSet.anodyneExtensions sq.ι :=
    SSet.anodyneExtensions_pushoutObjObjι' sq hi
  have hp : SSet.modelCategoryQuillen.J.rlp (Limits.terminalIsTerminal.from Q) := by
    rw [← SSet.modelCategoryQuillen.fibration_iff]
    exact (isFibrant_iff Q).1 inferInstance
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hbox
  exact hbox _ hp

/-- Precomposition along any anodyne extension into a Kan complex is a bicategorical
equivalence of functor quasicategories. -/
theorem pre_anodyne_isBicategoricalEquivalence
    {A B Q : SSet.{u}} {i : A ⟶ B} [SSet.KanComplex Q]
    (hi : SSet.anodyneExtensions i) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk ((MonoidalClosed.pre i).app Q) :
        internalHomQCat B Q inferInstance ⟶
          internalHomQCat A Q inferInstance) :=
  monoRLP_isBicategoricalEquivalence _ (pre_anodyne_mem_monomorphisms_rlp hi)

/-- A strict retraction together with a simplicial homotopy from `r ≫ i` to `𝟙 B` upgrades a
map between Kan complexes to a bicategorical adjoint equivalence. -/
noncomputable def bicategoricalEquivalence_of_kan_retract_homotopy
    {A B : SSet.{u}} (i : A ⟶ B) (r : B ⟶ A)
    [SSet.KanComplex A] [SSet.KanComplex B]
    (hir : i ≫ r = 𝟙 A)
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom B).obj B) (MonoidalClosed.curry' (r ≫ i)))
      (SSet.unitHomEquiv ((ihom B).obj B) (MonoidalClosed.curry' (𝟙 B)))) :
    Bicategory.Equivalence
      (⟨A, inferInstance⟩ : SSet.QCat.{u})
      (⟨B, inferInstance⟩ : SSet.QCat.{u}) := by
  let QA : SSet.QCat.{u} := ⟨A, inferInstance⟩
  let QB : SSet.QCat.{u} := ⟨B, inferInstance⟩
  let f : QA ⟶ QB := ObjectProperty.homMk i
  let g : QB ⟶ QA := ObjectProperty.homMk r
  letI : Category (QA ⟶ QA) := SSet.QCat.bicategory.homCategory QA QA
  letI : Category (QB ⟶ QB) := SSet.QCat.bicategory.homCategory QB QB
  have hfg : f ≫ g = 𝟙 QA := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hir
  have he : EdgeIsEquivalence e :=
    edgeIsEquivalence_of_kan ((ihom B).obj B) e
  let unit : 𝟙 QA ≅ f ≫ g := eqToIso hfg.symm
  let counit : g ≫ f ≅ 𝟙 QB :=
    twoIsoOfInternalHomEquivalenceEdge (f := g ≫ f) (g := 𝟙 QB) e he
  exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit

/-- Any anodyne extension between Kan complexes is a bicategorical equivalence (simplicial
homotopy equivalence). -/
theorem isBicategoricalEquivalence_of_anodyne_of_kan
    {A B : SSet.{u}} {i : A ⟶ B} [SSet.KanComplex A] [SSet.KanComplex B]
    (hi : SSet.anodyneExtensions i) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk i :
        (⟨A, inferInstance⟩ : SSet.QCat.{u}) ⟶
          (⟨B, inferInstance⟩ : SSet.QCat.{u})) := by
  obtain ⟨r, hir⟩ := exists_retraction_of_anodyne_of_kan hi
  let p := (MonoidalClosed.pre i).app B
  have hp : (monomorphisms SSet.{u}).rlp p := pre_anodyne_mem_monomorphisms_rlp hi
  have hlift : HasLiftingProperty equivalenceEndpointsInclusion.{u} p :=
    hp _ (monomorphisms.infer_property _)
  have : HasLiftingProperty equivalenceEndpointsInclusion.{u} p := hlift
  let v₀ : ((ihom B).obj B) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom B).obj B) (MonoidalClosed.curry' (r ≫ i))
  let v₁ : ((ihom B).obj B) _⦋0⦌ :=
    SSet.unitHomEquiv ((ihom B).obj B) (MonoidalClosed.curry' (𝟙 B))
  let u : EquivalenceEndpoints.{u} ⟶ (ihom B).obj B :=
    { app := fun U ↦ ↾fun z ↦ match equivalenceEndpointLabel z with
        | .zero => ((ihom B).obj B).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v₀
        | .one => ((ihom B).obj B).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v₁
      naturality := fun U V α ↦ by
        ext z
        dsimp
        rw [equivalenceEndpointLabel_map]
        cases equivalenceEndpointLabel z
        · change ((ihom B).obj B).map (SimplexCategory.const V.unop ⦋0⦌ 0).op v₀ =
            ((ihom B).obj B).map α (((ihom B).obj B).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v₀)
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl
        · change ((ihom B).obj B).map (SimplexCategory.const V.unop ⦋0⦌ 0).op v₁ =
            ((ihom B).obj B).map α (((ihom B).obj B).map (SimplexCategory.const U.unop ⦋0⦌ 0).op v₁)
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl }
  let c : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom A).obj B :=
    SSet.const (SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' i))
  have hpv₀ : p.app (op ⦋0⦌) v₀ =
      SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' i) := by
    apply (SSet.unitHomEquiv ((ihom A).obj B)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    change MonoidalClosed.uncurry'
      (MonoidalClosed.curry' (r ≫ i) ≫ (MonoidalClosed.pre i).app B) = i
    simp only [MonoidalClosed.uncurry', MonoidalClosed.uncurry_pre_app, MonoidalClosed.curry',
      MonoidalClosed.uncurry_curry]
    rw [← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, hir, Category.id_comp]
  have hpv₁ : p.app (op ⦋0⦌) v₁ =
      SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' i) := by
    apply (SSet.unitHomEquiv ((ihom A).obj B)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply MonoidalClosed.uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    change MonoidalClosed.uncurry'
      (MonoidalClosed.curry' (𝟙 B) ≫ (MonoidalClosed.pre i).app B) = i
    simp only [MonoidalClosed.uncurry', MonoidalClosed.uncurry_pre_app, MonoidalClosed.curry',
      MonoidalClosed.uncurry_curry]
    rw [← MonoidalCategory.rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
      Category.comp_id]
  have hcomm : u ≫ p = equivalenceEndpointsInclusion.{u} ≫ c := by
    ext U z
    change p.app U (u.app U z) =
      ((ihom A).obj B).map (SimplexCategory.const U.unop ⦋0⦌ 0).op
        (SSet.unitHomEquiv ((ihom A).obj B) (MonoidalClosed.curry' i))
    dsimp [u]
    cases equivalenceEndpointLabel z
    · dsimp only
      rw [NatTrans.naturality_apply, hpv₀]
    · dsimp only
      rw [NatTrans.naturality_apply, hpv₁]
  let sq : CommSq u equivalenceEndpointsInclusion.{u} p c := ⟨hcomm⟩
  let l : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom B).obj B := sq.lift
  let fwdHom : equivalenceIntervalZero.{u} ⟶ equivalenceIntervalOne.{u} := PUnit.unit
  let fwd := CategoryTheory.nerve.edgeMk fwdHom
  have hsrc : l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero.{u}) = v₀ := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app sq.fac_left (op ⦋0⦌))
      (CategoryTheory.nerveEquiv.symm EquivalenceEndpoint.zero)
    have hconst : (SimplexCategory.const (⦋0⦌ : SimplexCategory) ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := by
      apply Quiver.Hom.unop_inj
      apply SimplexCategory.Hom.ext
      ext i
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      exact hi.symm
    change l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero.{u}) =
      ((ihom B).obj B).map (SimplexCategory.const (⦋0⦌ : SimplexCategory) ⦋0⦌ 0).op v₀ at h
    rw [hconst, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h
    exact h
  have htgt : l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne.{u}) = v₁ := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app sq.fac_left (op ⦋0⦌))
      (CategoryTheory.nerveEquiv.symm EquivalenceEndpoint.one)
    have hconst : (SimplexCategory.const (⦋0⦌ : SimplexCategory) ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) := by
      apply Quiver.Hom.unop_inj
      apply SimplexCategory.Hom.ext
      ext i
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      exact hi.symm
    change l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne.{u}) =
      ((ihom B).obj B).map (SimplexCategory.const (⦋0⦌ : SimplexCategory) ⦋0⦌ 0).op v₁ at h
    rw [hconst, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h
    exact h
  let e : SSet.Edge v₀ v₁ :=
    SSet.Edge.castEndpoints hsrc.symm htgt.symm (fwd.map l)
  exact ⟨bicategoricalEquivalence_of_kan_retract_homotopy i r hir e, rfl⟩

/-- If `coherentArrowRightMappingSpaceMap C` is anodyne, it is a bicategorical equivalence
of Kan complexes. -/
theorem coherentArrowRightMappingSpaceMap_isBicategoricalEquivalence_of_anodyne
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    [∀ A B : C, SSet.KanComplex (A ⟶[SSet] B)] {X Y : C}
    (han : SSet.anodyneExtensions
      (coherentArrowRightMappingSpaceMap C (X := X) (Y := Y))) :
    IsBicategoricalEquivalence (coherentArrowRightMappingSpaceQCatMap C X Y) :=
  isBicategoricalEquivalence_of_anodyne_of_kan han

/-- If `coherentArrowLeftMappingSpaceMap C` is anodyne, it is a bicategorical equivalence
of Kan complexes. -/
theorem coherentArrowLeftMappingSpaceMap_isBicategoricalEquivalence_of_anodyne
    (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
    [∀ A B : C, SSet.KanComplex (A ⟶[SSet] B)] {X Y : C}
    (han : SSet.anodyneExtensions
      (coherentArrowLeftMappingSpaceMap C (X := X) (Y := Y))) :
    IsBicategoricalEquivalence (coherentArrowLeftMappingSpaceQCatMap C X Y) :=
  isBicategoricalEquivalence_of_anodyne_of_kan han

/-! ## Low-dimensional strict bijectivity of the right mapping-space comparison -/

section RightMappingSpaceLowDim

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]

/-- Unpack an `n`-simplex of `rightMappingSpace (SimplicialNerve C) x y` to its underlying
`(n + 1)`-simplex of `SimplicialNerve C`. -/
noncomputable def rightMappingSpaceSimplex {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).obj (op (SimplexCategory.mk (n + 1))) :=
  let u := (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n)) z
  let uUnder := SSet.opObjEquiv u
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op
  let a₀ := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let ψ := (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a₀)
    (SSet.yonedaEquiv.symm uUnder)
  let j : simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      (CategoryTheory.SimplicialNerve C).op :=
    forgetAugmentation.{u}.map ψ.1
  SSet.opObjEquiv (SSet.yonedaEquiv ((rightConeUnderStdSimplexIso n).inv ≫ j))

/-- Two simplices of the right mapping space agree if their underlying coherent-nerve
simplices agree. -/
theorem rightMappingSpaceSimplex_injective {n : ℕ} {X Y : C}
    {z₁ z₂ : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))}
    (h : rightMappingSpaceSimplex C z₁ = rightMappingSpaceSimplex C z₂) :
    z₁ = z₂ := by
  dsimp only [rightMappingSpaceSimplex] at h
  have h1 := SSet.opObjEquiv.injective h
  have h2 := SSet.yonedaEquiv.injective h1
  have h3 := (cancel_epi (rightConeUnderStdSimplexIso n).inv).1 h2
  have h4 := augmentedMapToEmptyAugmentation_ext h3
  have h5 : (relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
      (emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op)
      (Δ[n] : SSet.{u})
      (emptyAugmentation.{u}.map
        (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))))
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv
        ((rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
          (op (SimplexCategory.mk n)) z₁))) =
    (relativeDaySliceOverMapFixedBaseEquiv
      (emptyAugmentation.{u}.obj (Δ[0] : SSet.{u}))
      (emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op)
      (Δ[n] : SSet.{u})
      (emptyAugmentation.{u}.map
        (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))))
      (SSet.yonedaEquiv.symm (SSet.opObjEquiv
        ((rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
          (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
          (op (SimplexCategory.mk n)) z₂))) := Subtype.ext h4
  have h6 := (relativeDaySliceOverMapFixedBaseEquiv _ _ _ _).injective h5
  have h7 := SSet.yonedaEquiv.symm.injective h6
  have h8 := SSet.opObjEquiv.injective h7
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    simpa only [rightMappingSpaceToOverSlice, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] using h8
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Unpacking the image of `coherentArrowRightMappingSpaceMap C` recovers the coherent
right-cone simplex. -/
theorem rightMappingSpaceSimplex_forward {n : ℕ} {X Y : C}
    (h : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n))) :
    rightMappingSpaceSimplex C
        ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h) =
      coherentArrowRightConeSimplex C h := by
  have hfst :
      (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
          (op (SimplexCategory.mk n))
        ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk n)) h) =
      coherentArrowRightConeOverSliceSimplex C h := by
    have hm := NatTrans.congr_app
      (coherentArrowRightMappingSpaceMap_fst (C := C) (X := X) (Y := Y))
      (op (SimplexCategory.mk n))
    exact ConcreteCategory.congr_hom hm h
  unfold rightMappingSpaceSimplex
  dsimp only
  rw [hfst]
  rw [show SSet.opObjEquiv (coherentArrowRightConeOverSliceSimplex C h) =
      SSet.yonedaEquiv (coherentArrowRightConeUnderSliceMap C h) from rfl]
  rw [Equiv.symm_apply_apply]
  dsimp only [coherentArrowRightConeUnderSliceMap]
  rw [Equiv.apply_symm_apply]
  dsimp only [fixedBaseDayConvolutionMapOfJoin, id]
  rw [forgetAugmentation_augmentedJoinMapOfUnderlying]
  unfold coherentArrowRightConeUnderSliceJoinMap
  rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem yonedaEquiv_stdSimplex_map_comp {X : SSet.{u}} {m n : SimplexCategory}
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

private theorem simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase
    {X K Q : SSet.{u}} {a : X ⟶ Q}
    (ψ : FixedBaseDayConvolutionMapOver
      (emptyAugmentation.{u}.obj X) (emptyAugmentation.{u}.obj Q) K
      (emptyAugmentation.{u}.map a)) :
    simplicialJoinLeftInclusion X K ≫ forgetAugmentation.{u}.map ψ.1 = a := by
  let F := emptyAugmentation.{u}.obj X
  let E := emptyAugmentation.{u}.obj K
  let G := emptyAugmentation.{u}.obj Q
  let _ := augmentedDayConvolution F E
  let ℓFE := augmentedDayInternalHomStructure F
    (CategoryTheory.MonoidalCategory.DayConvolution.convolution F E)
  let ℓG := augmentedDayInternalHomStructure F G
  ext j x
  rcases j with ⟨j⟩
  have hstar := ConcreteCategory.congr_hom
    (congrFun (congrArg Subtype.val ψ.2) (Opposite.op (WithInitial.of j))) x
  have hlhs :
      ConcreteCategory.hom
          (((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom ((forgetAugmentation.{u}.map ψ.1).app (Opposite.op j))
          (ConcreteCategory.hom ((simplicialJoinLeftInclusion X K).app (Opposite.op j)) x) := by
    have h1 :
        ((augmentedDayHomEquiv F E G ψ.1).app (Opposite.op WithInitial.star)
            (emptyAugmentationStarPoint K)).1 (Opposite.op (WithInitial.of j)) =
          ConcreteCategory.hom
            ((ℓFE.coev_app.app (Opposite.op WithInitial.star) ≫
              (ℓFE.map ψ.1 ℓG).app (Opposite.op WithInitial.star)) ≫
                ℓG.π (Opposite.op WithInitial.star) (Opposite.op (WithInitial.of j)))
            (emptyAugmentationStarPoint K) := rfl
    rw [h1, Category.assoc, ℓFE.map_app_comp_π, ← Category.assoc, ℓFE.coev_app_π]
    let unitMap :=
      (CategoryTheory.MonoidalCategory.DayConvolution.unit F E).app
        (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star)
    let targetMap := ψ.1.app
      (Opposite.op (WithInitial.of j) ⊗ Opposite.op WithInitial.star)
    have hcurry := ConcreteCategory.congr_hom
      (MonoidalClosed.curry_natural_right unitMap targetMap)
      (emptyAugmentationStarPoint K)
    change ConcreteCategory.hom
      (ConcreteCategory.hom
        (MonoidalClosed.curry unitMap ≫
          (ihom ((F, E).1.obj
            (Opposite.op (WithInitial.of j), Opposite.op WithInitial.star).1)).map
              targetMap)
        (emptyAugmentationStarPoint K)) x = _
    rw [← hcurry]
    let _ : Unique (E.obj (Opposite.op WithInitial.star)) :=
      (Limits.Types.isTerminalEquivUnique _) (emptyAugmentationStarIsTerminal K)
    have hp : emptyAugmentationStarPoint K =
        (default : E.obj (Opposite.op WithInitial.star)) := Subsingleton.elim _ _
    exact congrArg
      (fun p ↦ ConcreteCategory.hom
        (ConcreteCategory.hom (MonoidalClosed.curry (unitMap ≫ targetMap)) p) x) hp
  have hrhs :
      ConcreteCategory.hom
          ((dayInternalHomStarOfMap (emptyAugmentation.{u}.map a)).1
            (Opposite.op (WithInitial.of j))) x =
        ConcreteCategory.hom (a.app (Opposite.op j)) x :=
    dayInternalHomStarOfMap_emptyAugmentation_apply a j x
  exact (hlhs.symm.trans hstar).trans hrhs

/-- The cone vertex of `rightMappingSpaceSimplex C z` is `Y`. -/
theorem rightMappingSpaceSimplex_obj_last {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (rightMappingSpaceSimplex C z).obj (extractionLast.{u} n) = Y := by
  let u := (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n)) z
  let uUnder := SSet.opObjEquiv u
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op
  let a₀ := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let ψ := (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a₀)
    (SSet.yonedaEquiv.symm uUnder)
  let j : simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      (CategoryTheory.SimplicialNerve C).op :=
    forgetAugmentation.{u}.map ψ.1
  have hleft : simplicialJoinLeftInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ j =
      SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y) := by
    exact simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase ψ
  have hconst :
      SSet.stdSimplex.map
          (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1)) 0) ≫
        ((rightConeUnderStdSimplexIso n).inv ≫ j) =
      SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y) := by
    rw [← simplicialJoinLeftInclusion_rightConeUnderStdSimplexIso]
    rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact hleft
  have hy := congrArg SSet.yonedaEquiv hconst
  rw [yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply] at hy
  have hop := congrArg SSet.opObjEquiv hy
  rw [SSet.op_map] at hop
  have hrev :
      SimplexCategory.rev.map
          (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1)) 0) =
        SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1))
          (Fin.last (n + 1)) := by
    apply SimplexCategory.Hom.ext
    ext i
    simp [SimplexCategory.rev, SimplexCategory.const]
    rfl
  change (CategoryTheory.SimplicialNerve C).map
      (SimplexCategory.rev.map
        (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk (n + 1)) 0)).op
      (rightMappingSpaceSimplex C z) = coherentNerveVertex C Y at hop
  rw [hrev] at hop
  have hobj := congrArg (fun F ↦ F.obj (CategoryTheory.SimplicialThickening.mk (ULift.up 0))) hop
  exact hobj

/-- Deleting the cone vertex of `rightMappingSpaceSimplex C z` yields the constant `n`-simplex
at `X`. -/
theorem rightMappingSpaceSimplex_last_face {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op
        (rightMappingSpaceSimplex C z) =
      (SSet.const (coherentNerveVertex C X)).app (op (SimplexCategory.mk n)) (zeroSimplex n) := by
  let u := (rightMappingSpaceToOverSlice (CategoryTheory.SimplicialNerve C)
    (coherentNerveVertex C X) (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n)) z
  have hcond := ConcreteCategory.congr_hom
    (NatTrans.congr_app
      (rightMappingSpace_condition (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y))
      (op (SimplexCategory.mk n))) z
  have hpt :
      (rightMappingSpaceToPoint (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)).app
          (op (SimplexCategory.mk n)) z = zeroSimplex n :=
    Subsingleton.elim _ _
  have hproj :
      (overSliceProjection (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n)) u =
      (SSet.const (coherentNerveVertex C X)).app (op (SimplexCategory.mk n)) (zeroSimplex n) := by
    simpa only [u, NatTrans.comp_app, ConcreteCategory.comp_apply, hpt, endpointVertex] using hcond
  let uUnder := SSet.opObjEquiv u
  let F := emptyAugmentation.{u}.obj (Δ[0] : SSet.{u})
  let G := emptyAugmentation.{u}.obj (CategoryTheory.SimplicialNerve C).op
  let a₀ := emptyAugmentation.{u}.map
    (SSet.yonedaEquiv.symm (coherentNerveOppositeVertex C Y))
  let ψ := (relativeDaySliceOverMapFixedBaseEquiv F G (Δ[n] : SSet.{u}) a₀)
    (SSet.yonedaEquiv.symm uUnder)
  let j : simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶
      (CategoryTheory.SimplicialNerve C).op :=
    forgetAugmentation.{u}.map ψ.1
  have hcone := congrArg (fun k ↦ k.app (op (SimplexCategory.mk n)) (identitySimplex n))
    (underSliceProjection_comp_eq_fixedBaseCone (CategoryTheory.SimplicialNerve C).op
      (coherentNerveOppositeVertex C Y) (Δ[n] : SSet.{u}) (SSet.yonedaEquiv.symm uUnder))
  have hunder :
      (underSliceProjection (CategoryTheory.SimplicialNerve C).op
        (coherentNerveOppositeVertex C Y)).app (op (SimplexCategory.mk n)) uUnder =
      (simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ j).app
        (op (SimplexCategory.mk n)) (identitySimplex n) := by
    simpa [uUnder, j, ψ, F, G, a₀, identitySimplex, SSet.yonedaEquiv_symm_app] using hcone
  have hface :
      (overSliceProjection (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C Y)).app (op (SimplexCategory.mk n)) u =
      (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.δ (Fin.last (n + 1))).op (rightMappingSpaceSimplex C z) := by
    unfold overSliceProjection
    change (ConcreteCategory.hom
        ((SSet.opFunctorCompOpFunctorIso.app (CategoryTheory.SimplicialNerve C)).hom.app
          (op (SimplexCategory.mk n))))
        (SSet.opObjEquiv.symm
          ((underSliceProjection (CategoryTheory.SimplicialNerve C).op
            (coherentNerveOppositeVertex C Y)).app (op (SimplexCategory.mk n)) uUnder)) = _
    rw [hunder]
    have hj :
        simplicialJoinRightInclusion (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ≫ j =
          SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫
            ((rightConeUnderStdSimplexIso n).inv ≫ j) := by
      rw [← simplicialJoinRightInclusion_rightConeUnderStdSimplexIso, Category.assoc,
        Iso.hom_inv_id_assoc]
    rw [hj]
    have hid : identitySimplex n = SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) := rfl
    have hy :
        (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫
            ((rightConeUnderStdSimplexIso n).inv ≫ j)).app
          (op (SimplexCategory.mk n)) (identitySimplex n) =
        (CategoryTheory.SimplicialNerve C).op.map
          (SimplexCategory.δ (0 : Fin (n + 2))).op
          (SSet.yonedaEquiv ((rightConeUnderStdSimplexIso n).inv ≫ j)) := by
      change SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) ≫
          ((rightConeUnderStdSimplexIso n).inv ≫ j)) = _
      exact yonedaEquiv_stdSimplex_map_comp _ _
    rw [hy]
    change SSet.opObjEquiv
      ((CategoryTheory.SimplicialNerve C).op.map
        (SimplexCategory.δ (0 : Fin (n + 2))).op
        (SSet.yonedaEquiv ((rightConeUnderStdSimplexIso n).inv ≫ j))) = _
    rw [SSet.op_map]
    have hδ :
        SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2))) =
          SimplexCategory.δ (Fin.last (n + 1)) := by
      simp
    change (CategoryTheory.SimplicialNerve C).map
        (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin (n + 2)))).op
        (rightMappingSpaceSimplex C z) = _
    rw [hδ]
    rfl
  exact hface.symm.trans hproj

/-- Every non-cone vertex of `rightMappingSpaceSimplex C z` is `X`. -/
theorem rightMappingSpaceSimplex_obj_castSucc {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n)))
    (i : Fin (n + 1)) :
    (rightMappingSpaceSimplex C z).obj
        (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) = X := by
  have h := congrArg
    (fun F ↦ F.obj (CategoryTheory.SimplicialThickening.mk (ULift.up i)))
    (rightMappingSpaceSimplex_last_face C z)
  change (rightMappingSpaceSimplex C z).obj
      (CategoryTheory.SimplicialThickening.mk
        (ULift.up ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom i))) =
    (coherentNerveVertex C X).obj
      (CategoryTheory.SimplicialThickening.mk
        (ULift.up ((SimplexCategory.const (SimplexCategory.mk n) (SimplexCategory.mk 0) 0).toOrderHom i))) at h
  have h1 : (rightMappingSpaceSimplex C z).obj
      (CategoryTheory.SimplicialThickening.mk (ULift.up i.castSucc)) =
      (coherentNerveVertex C X).obj (CategoryTheory.SimplicialThickening.mk (ULift.up 0)) := by
    simpa [SimplexCategory.δ, Fin.succAbove_last, SimplexCategory.const] using h
  exact h1

/-- Extracting the `n`-simplex along `extractionPathSimplex n` from `rightMappingSpaceSimplex C z`. -/
def rightMappingSpaceRawExtraction {n : ℕ} {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk n))) :
    (X ⟶[SSet] Y).obj (op (SimplexCategory.mk n)) :=
  (eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
    (rightMappingSpaceSimplex_obj_castSucc C z 0)
    (rightMappingSpaceSimplex_obj_last C z))).app (op (SimplexCategory.mk n))
    (((rightMappingSpaceSimplex C z).map
      (extractionFirst.{u} n) (extractionLast.{u} n)).app
        (op (SimplexCategory.mk n)) (extractionPathSimplex n))

private theorem eqToHom_app_heq {A B : SSet.{u}} (h : A = B) (k : SimplexCategoryᵒᵖ) (x : A.obj k) :
    HEq ((eqToHom h).app k x) x := by
  subst h
  rfl

private theorem eId_comp_eqToHom_eq_eId {A B : C} (h : A = B) :
    CategoryTheory.eId SSet A ≫
      eqToHom (congrArg₂ (fun U V : C ↦ U ⟶[SSet] V) h h) =
      CategoryTheory.eId SSet B := by
  subst h
  simp

/-- At dimension `0`, `coherentArrowRightMappingSpaceMap C` is surjective. -/
theorem coherentArrowRightMappingSpaceMap_app_zero_surjective {X Y : C} :
    Function.Surjective
      ((coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).app
        (op (SimplexCategory.mk 0))) := by
  intro z
  refine ⟨rightMappingSpaceRawExtraction C z, ?_⟩
  apply rightMappingSpaceSimplex_injective C
  rw [rightMappingSpaceSimplex_forward]
  let σ := rightMappingSpaceSimplex C z
  let h := rightMappingSpaceRawExtraction C z
  change coherentArrowRightConeSimplex C h = σ
  have h0 : σ.obj (extractionFirst.{u} 0) = X := rightMappingSpaceSimplex_obj_castSucc C z 0
  have h1 : σ.obj (extractionLast.{u} 0) = Y := rightMappingSpaceSimplex_obj_last C z
  have hobj : ∀ i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} 0),
      (coherentArrowRightConeSimplex C h).obj i = σ.obj i := by
    rintro ⟨⟨i⟩⟩
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  apply CategoryTheory.EnrichedFunctor.ext SSet hobj
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  fin_cases i <;> fin_cases j
  · change (coherentArrowRightConeSimplex C h).map (extractionFirst.{u} 0) (extractionFirst.{u} 0) ≫
        eqToHom _ = σ.map (extractionFirst.{u} 0) (extractionFirst.{u} 0)
    have : IsIso (CategoryTheory.eId SSet (extractionFirst.{u} 0)) :=
      (CoherentNervePathFiltration.Path.thickPathSelfEIdIso (extractionFirst.{u} 0)).isIso_hom
    apply (cancel_epi (CategoryTheory.eId SSet (extractionFirst.{u} 0))).1
    rw [← Category.assoc, (coherentArrowRightConeSimplex C h).map_id, σ.map_id]
    exact eId_comp_eqToHom_eq_eId C (hobj (extractionFirst.{u} 0))
  · change (coherentArrowRightConeSimplex C h).map (extractionFirst.{u} 0) (extractionLast.{u} 0) ≫
        eqToHom _ = σ.map (extractionFirst.{u} 0) (extractionLast.{u} 0)
    apply CoherentNerveHomotopyInverse.TriangleData.edgePathNerve_ext_of_vertex
    have hpath : CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex.{u} =
        extractionPathSimplex.{u} 0 := by
      exact CategoryTheory.Functor.ext
        (fun a ↦ (CoherentNerveHomotopyInverse.TriangleData.edgePath_eq_full _).trans
          (CoherentNerveHomotopyInverse.TriangleData.edgePath_eq_full _).symm)
        (fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [hpath]
    have hL := rightConeExtraction_heq C h
    have hR : HEq (σ.map (extractionFirst.{u} 0) (extractionLast.{u} 0) |>.app
        (op (SimplexCategory.mk 0)) (extractionPathSimplex 0)) h := by
      dsimp only [h, rightMappingSpaceRawExtraction]
      exact (eqToHom_app_heq _ _ _).symm
    apply eq_of_heq
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact (eqToHom_app_heq _ _ _).trans (hL.trans hR.symm)
  · ext U x
    exact ((by decide : ¬ (ULift.up (1 : Fin 2) : ExtractionOrdinal.{u} 0) ≤ ULift.up 0)
      (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
  · change (coherentArrowRightConeSimplex C h).map (extractionLast.{u} 0) (extractionLast.{u} 0) ≫
        eqToHom _ = σ.map (extractionLast.{u} 0) (extractionLast.{u} 0)
    have : IsIso (CategoryTheory.eId SSet (extractionLast.{u} 0)) :=
      (CoherentNervePathFiltration.Path.thickPathSelfEIdIso (extractionLast.{u} 0)).isIso_hom
    apply (cancel_epi (CategoryTheory.eId SSet (extractionLast.{u} 0))).1
    rw [← Category.assoc, (coherentArrowRightConeSimplex C h).map_id, σ.map_id]
    exact eId_comp_eqToHom_eq_eId C (hobj (extractionLast.{u} 0))

/-- At dimension `0`, `coherentArrowRightMappingSpaceMap C` is bijective. -/
theorem coherentArrowRightMappingSpaceMap_app_zero_bijective {X Y : C} :
    Function.Bijective
      ((coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).app
        (op (SimplexCategory.mk 0))) :=
  ⟨(mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app _).1 (coherentArrowRightMappingSpaceMap_mono C) _),
    coherentArrowRightMappingSpaceMap_app_zero_surjective C⟩

private theorem subsingleton_path_nerve_ext {α : Type u} [LinearOrder α]
    {x y : CategoryTheory.SimplicialThickening α} [Subsingleton (x ⟶ y)]
    {Z : SSet.{u}} {a b : (x ⟶[SSet] y) ⟶ Z}
    (v : (x ⟶[SSet] y).obj (op (SimplexCategory.mk 0)))
    (hv : a.app (op (SimplexCategory.mk 0)) v = b.app (op (SimplexCategory.mk 0)) v) :
    a = b := by
  ext U p
  let c : U.unop ⟶ SimplexCategory.mk 0 := SimplexCategory.const U.unop (SimplexCategory.mk 0) 0
  have hp : p = (x ⟶[SSet] y).map c.op v :=
    CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _) (by intros; rfl)
  rw [hp]
  have ha := ConcreteCategory.congr_hom (a.naturality c.op) v
  have hb := ConcreteCategory.congr_hom (b.naturality c.op) v
  exact (ha.trans (congrArg (Z.map c.op) hv)).trans hb.symm

private theorem trianglePathNerveIso_hom_identitySimplex :
    CoherentNerveHomotopyInverse.trianglePathNerveIso.{u}.hom.app
        (op (SimplexCategory.mk 1)) (identitySimplex 1) =
      extractionPathSimplex.{u} 1 := by
  refine CategoryTheory.Functor.ext (h_obj := fun a ↦ ?_)
    (h_map := fun _ _ _ ↦ Subsingleton.elim _ _)
  ·
    classical
    apply CoherentNerveHomotopyInverse.trianglePathOrderIso.injective
    have hL :
        CoherentNerveHomotopyInverse.trianglePathOrderIso
          ((CoherentNerveHomotopyInverse.trianglePathNerveIso.{u}.hom.app
            (op (SimplexCategory.mk 1)) (identitySimplex 1)).obj a) = a := by
      change CoherentNerveHomotopyInverse.trianglePathOrderIso
        (CoherentNerveHomotopyInverse.trianglePathOrderIso.symm a) = a
      exact CoherentNerveHomotopyInverse.trianglePathOrderIso.apply_symm_apply a
    rw [hL]
    fin_cases a
    · symm
      change (if (ULift.up (1 : Fin 3) : ULift.{u, 0} (Fin 3)) ∈
          (extractionPath.{u} (n := 1) 0).I then (1 : Fin 2) else 0) = 0
      have hnot : ¬ ((ULift.up (1 : Fin 3) : ULift.{u, 0} (Fin 3)) ∈
          (extractionPath.{u} (n := 1) 0).I) := by
        change ¬ ((1 : Fin 3) ≤ 0 ∨ (1 : Fin 3) = 2)
        decide
      simp [hnot]
    · symm
      change (if (ULift.up (1 : Fin 3) : ULift.{u, 0} (Fin 3)) ∈
          (extractionPath.{u} (n := 1) 1).I then (1 : Fin 2) else 0) = 1
      have hmem : (ULift.up (1 : Fin 3) : ULift.{u, 0} (Fin 3)) ∈
          (extractionPath.{u} (n := 1) 1).I := by
        change (1 : Fin 3) ≤ 1 ∨ (1 : Fin 3) = 2
        decide
      simp [hmem]

private theorem map_app_heq_of_eq {n : ℕ}
    {σ₁ σ₂ : (CategoryTheory.SimplicialNerve C).obj (op (SimplexCategory.mk n))}
    (heq : σ₁ = σ₂)
    (x y : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin (n + 1))))
    (U : SimplexCategoryᵒᵖ) (p : (x ⟶[SSet] y).obj U) :
    HEq ((σ₁.map x y).app U p) ((σ₂.map x y).app U p) := by
  subst heq
  rfl

private theorem map_app_heq_of_obj_eq {α : Type u} [LinearOrder α]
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

private theorem subsingleton_path_heq {α : Type u} [LinearOrder α]
    {x₁ x₂ y₁ y₂ : CategoryTheory.SimplicialThickening α}
    (hx : x₁ = x₂) (hy : y₁ = y₂) [Subsingleton (x₂ ⟶ y₂)]
    (U : SimplexCategoryᵒᵖ)
    (p₁ : (x₁ ⟶[SSet] y₁).obj U) (p₂ : (x₂ ⟶[SSet] y₂).obj U) :
    HEq p₁ p₂ := by
  subst hx; subst hy
  exact heq_of_eq (CategoryTheory.Functor.ext
    (fun _ ↦ Subsingleton.elim _ _) (by intros; rfl))

private theorem eComp_eId_app_zero {X Y : C}
    (f : (X ⟶[SSet] Y).obj (op (SimplexCategory.mk 0))) :
    (CategoryTheory.eComp SSet X X Y).app (op (SimplexCategory.mk 0))
      ((CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit, f) = f := by
  have hid := ConcreteCategory.congr_hom
    (NatTrans.congr_app (CategoryTheory.EnrichedCategory.id_comp (V := SSet) X Y)
      (op (SimplexCategory.mk 0))) f
  exact hid

private theorem eComp_eId_app_zero_heq {A B D X : C}
    (hA : A = X) (hB : B = X)
    (e : (A ⟶[SSet] B).obj (op (SimplexCategory.mk 0)))
    (f : (B ⟶[SSet] D).obj (op (SimplexCategory.mk 0)))
    (he : HEq e ((CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit)) :
    HEq ((CategoryTheory.eComp SSet A B D).app (op (SimplexCategory.mk 0)) (e, f)) f := by
  subst hA; subst hB
  rw [eq_of_heq he]
  exact heq_of_eq (eComp_eId_app_zero C f)

private theorem rightMappingSpaceSimplex_one_map01_eq_eId {X Y : C}
    (z : (rightMappingSpace (CategoryTheory.SimplicialNerve C)
      (coherentNerveVertex C X) (coherentNerveVertex C Y)).obj
        (op (SimplexCategory.mk 1)))
    (p01 : (CoherentNerveHomotopyInverse.triangleZero.{u} ⟶[SSet]
      CoherentNerveHomotopyInverse.triangleOne.{u}).obj (op (SimplexCategory.mk 0))) :
    HEq
      (((rightMappingSpaceSimplex C z).map
        CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleOne.{u}).app
          (op (SimplexCategory.mk 0)) p01)
      ((CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit) := by
  let σ := rightMappingSpaceSimplex C z
  have hface := rightMappingSpaceSimplex_last_face C z
  let v : (CoherentNerveHomotopyInverse.edgeZero.{u} ⟶[SSet]
      CoherentNerveHomotopyInverse.edgeOne.{u}).obj (op (SimplexCategory.mk 0)) :=
    CoherentNerveHomotopyInverse.TriangleData.edgeFullPathVertex
  have hmap_heq :
      HEq
        ((((CategoryTheory.SimplicialNerve C).map
            (SimplexCategory.δ (Fin.last 2)).op σ).map
            CoherentNerveHomotopyInverse.edgeZero.{u}
            CoherentNerveHomotopyInverse.edgeOne.{u}).app
              (op (SimplexCategory.mk 0)) v)
        ((((SSet.const (coherentNerveVertex C X)).app
            (op (SimplexCategory.mk 1)) (zeroSimplex 1)).map
            CoherentNerveHomotopyInverse.edgeZero.{u}
            CoherentNerveHomotopyInverse.edgeOne.{u}).app
              (op (SimplexCategory.mk 0)) v) := by
    rw [hface]
  have hL :
      HEq
        ((((CategoryTheory.SimplicialNerve C).map
            (SimplexCategory.δ (Fin.last 2)).op σ).map
            CoherentNerveHomotopyInverse.edgeZero.{u}
            CoherentNerveHomotopyInverse.edgeOne.{u}).app
              (op (SimplexCategory.mk 0)) v)
        ((σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
          CoherentNerveHomotopyInverse.triangleOne.{u}).app
            (op (SimplexCategory.mk 0)) p01) := by
    have : Subsingleton (CoherentNerveHomotopyInverse.triangleZero.{u} ⟶
        CoherentNerveHomotopyInverse.triangleOne.{u}) := by
      constructor
      intro P Q
      apply CategoryTheory.SimplicialThickening.Path.ext
      ext t
      obtain ⟨t⟩ := t
      fin_cases t
      · exact ⟨fun _ ↦ Q.left, fun _ ↦ P.left⟩
      · exact ⟨fun _ ↦ Q.right, fun _ ↦ P.right⟩
      · exact ⟨fun ht ↦ (by decide : ¬ (2 : Fin 3) ≤ 1) (P.le_right _ ht) |>.elim,
               fun ht ↦ (by decide : ¬ (2 : Fin 3) ≤ 1) (Q.le_right _ ht) |>.elim⟩
    let G := CategoryTheory.SimplicialThickening.functor
      (SimplexCategory.δ (Fin.last 2)).toOrderHom.uliftMap
    have hx : G.obj CoherentNerveHomotopyInverse.edgeZero.{u} =
        CoherentNerveHomotopyInverse.triangleZero.{u} := by
      change CategoryTheory.SimplicialThickening.mk (ULift.up ((SimplexCategory.δ (Fin.last 2)).toOrderHom 0)) = _
      simp [SimplexCategory.δ]
    have hy : G.obj CoherentNerveHomotopyInverse.edgeOne.{u} =
        CoherentNerveHomotopyInverse.triangleOne.{u} := by
      change CategoryTheory.SimplicialThickening.mk (ULift.up ((SimplexCategory.δ (Fin.last 2)).toOrderHom 1)) = _
      simp [SimplexCategory.δ]
      decide
    apply map_app_heq_of_obj_eq C σ hx hy
    exact subsingleton_path_heq hx hy (op (SimplexCategory.mk 0)) _ _
  have hR :
      HEq
        ((((SSet.const (coherentNerveVertex C X)).app
            (op (SimplexCategory.mk 1)) (zeroSimplex 1)).map
            CoherentNerveHomotopyInverse.edgeZero.{u}
            CoherentNerveHomotopyInverse.edgeOne.{u}).app
              (op (SimplexCategory.mk 0)) v)
        ((CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit) := by
    let z0 : CategoryTheory.SimplicialThickening (ULift.{u, 0} (Fin 1)) :=
      CategoryTheory.SimplicialThickening.mk (ULift.up 0)
    have hid :
        ((coherentNerveVertex C X).map z0 z0).app (op (SimplexCategory.mk 0))
          ((CategoryTheory.eId SSet z0).app (op (SimplexCategory.mk 0)) PUnit.unit) =
        (CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit := by
      have hm := ConcreteCategory.congr_hom
        (NatTrans.congr_app ((coherentNerveVertex C X).map_id z0) (op (SimplexCategory.mk 0)))
        PUnit.unit
      exact hm
    rw [← hid]
    have : Subsingleton (z0 ⟶ z0) := by
      constructor
      intro P Q
      apply CategoryTheory.SimplicialThickening.Path.ext
      ext t
      obtain ⟨t⟩ := t
      fin_cases t
      exact ⟨fun _ ↦ Q.left, fun _ ↦ P.left⟩
    let G := CategoryTheory.SimplicialThickening.functor
      (SimplexCategory.const (SimplexCategory.mk 1) (SimplexCategory.mk 0) 0).toOrderHom.uliftMap
    have hx : G.obj CoherentNerveHomotopyInverse.edgeZero.{u} = z0 := rfl
    have hy : G.obj CoherentNerveHomotopyInverse.edgeOne.{u} = z0 := rfl
    apply map_app_heq_of_obj_eq C (coherentNerveVertex C X) hx hy
    exact subsingleton_path_heq hx hy (op (SimplexCategory.mk 0)) _ _
  exact hL.symm.trans (hmap_heq.trans hR)

/-- At dimension `1`, `coherentArrowRightMappingSpaceMap C` is surjective. -/
theorem coherentArrowRightMappingSpaceMap_app_one_surjective {X Y : C} :
    Function.Surjective
      ((coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).app
        (op (SimplexCategory.mk 1))) := by
  intro z
  refine ⟨rightMappingSpaceRawExtraction C z, ?_⟩
  apply rightMappingSpaceSimplex_injective C
  rw [rightMappingSpaceSimplex_forward]
  let σ := rightMappingSpaceSimplex C z
  let h := rightMappingSpaceRawExtraction C z
  let τ := coherentArrowRightConeSimplex C h
  change τ = σ
  have h0 : σ.obj CoherentNerveHomotopyInverse.triangleZero.{u} = X :=
    rightMappingSpaceSimplex_obj_castSucc C z 0
  have h1 : σ.obj CoherentNerveHomotopyInverse.triangleOne.{u} = X :=
    rightMappingSpaceSimplex_obj_castSucc C z 1
  have h2 : σ.obj CoherentNerveHomotopyInverse.triangleTwo.{u} = Y :=
    rightMappingSpaceSimplex_obj_last C z
  have hobj : ∀ i : CategoryTheory.SimplicialThickening (ExtractionOrdinal.{u} 1),
      τ.obj i = σ.obj i := by
    rintro ⟨⟨i⟩⟩
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
  have hsub01 : Subsingleton (CoherentNerveHomotopyInverse.triangleZero.{u} ⟶
      CoherentNerveHomotopyInverse.triangleOne.{u}) := by
    constructor
    intro P Q
    apply CategoryTheory.SimplicialThickening.Path.ext
    ext t
    obtain ⟨t⟩ := t
    fin_cases t
    · exact ⟨fun _ ↦ Q.left, fun _ ↦ P.left⟩
    · exact ⟨fun _ ↦ Q.right, fun _ ↦ P.right⟩
    · exact ⟨fun ht ↦ ((by decide : ¬ (2 : Fin 3) ≤ 1) (P.le_right _ ht)).elim,
             fun ht ↦ ((by decide : ¬ (2 : Fin 3) ≤ 1) (Q.le_right _ ht)).elim⟩
  have hsub12 : Subsingleton (CoherentNerveHomotopyInverse.triangleOne.{u} ⟶
      CoherentNerveHomotopyInverse.triangleTwo.{u}) := by
    constructor
    intro P Q
    apply CategoryTheory.SimplicialThickening.Path.ext
    ext t
    obtain ⟨t⟩ := t
    fin_cases t
    · exact ⟨fun ht ↦ ((by decide : ¬ (1 : Fin 3) ≤ 0) (P.left_le _ ht)).elim,
             fun ht ↦ ((by decide : ¬ (1 : Fin 3) ≤ 0) (Q.left_le _ ht)).elim⟩
    · exact ⟨fun _ ↦ Q.left, fun _ ↦ P.left⟩
    · exact ⟨fun _ ↦ Q.right, fun _ ↦ P.right⟩
  let p01 : (CoherentNerveHomotopyInverse.triangleZero.{u} ⟶[SSet]
      CoherentNerveHomotopyInverse.triangleOne.{u}).obj (op (SimplexCategory.mk 0)) :=
    CategoryTheory.Functor.const _ |>.obj
      ⟨{k | k.down = 0 ∨ k.down = 1}, Or.inl rfl, Or.inr rfl,
        by rintro ⟨k⟩ (hk | hk) <;> subst hk <;> decide,
        by rintro ⟨k⟩ (hk | hk) <;> subst hk <;> decide⟩
  let p12 : (CoherentNerveHomotopyInverse.triangleOne.{u} ⟶[SSet]
      CoherentNerveHomotopyInverse.triangleTwo.{u}).obj (op (SimplexCategory.mk 0)) :=
    CategoryTheory.Functor.const _ |>.obj
      ⟨{k | k.down = 1 ∨ k.down = 2}, Or.inl rfl, Or.inr rfl,
        by rintro ⟨k⟩ (hk | hk) <;> subst hk <;> decide,
        by rintro ⟨k⟩ (hk | hk) <;> subst hk <;> decide⟩
  have h01_σ : HEq
      ((σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleOne.{u}).app (op (SimplexCategory.mk 0)) p01)
      ((CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit) :=
    rightMappingSpaceSimplex_one_map01_eq_eId C z p01
  have h01_τ : HEq
      ((τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleOne.{u}).app (op (SimplexCategory.mk 0)) p01)
      ((CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit) := by
    have hfor := rightMappingSpaceSimplex_forward C h
    have hτ := rightMappingSpaceSimplex_one_map01_eq_eId C
      ((coherentArrowRightMappingSpaceMap C).app (op (SimplexCategory.mk 1)) h) p01
    exact (map_app_heq_of_eq C hfor.symm
      CoherentNerveHomotopyInverse.triangleZero.{u}
      CoherentNerveHomotopyInverse.triangleOne.{u}
      (op (SimplexCategory.mk 0)) p01).trans hτ
  have h02_eq :
      τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u} ≫
        eqToHom (congrArg₂ (fun A B : C ↦ A ⟶[SSet] B)
          (hobj CoherentNerveHomotopyInverse.triangleZero.{u})
          (hobj CoherentNerveHomotopyInverse.triangleTwo.{u})) =
      σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u} := by
    apply (cancel_epi CoherentNerveHomotopyInverse.trianglePathNerveIso.{u}.hom).1
    apply SSet.yonedaEquiv.injective
    change ((τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u} ≫ eqToHom _).app
          (op (SimplexCategory.mk 1)))
        (CoherentNerveHomotopyInverse.trianglePathNerveIso.{u}.hom.app
          (op (SimplexCategory.mk 1)) (identitySimplex 1)) =
      (σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u}).app
          (op (SimplexCategory.mk 1))
        (CoherentNerveHomotopyInverse.trianglePathNerveIso.{u}.hom.app
          (op (SimplexCategory.mk 1)) (identitySimplex 1))
    rw [trianglePathNerveIso_hom_identitySimplex]
    have hL := rightConeExtraction_heq C h
    have hR : HEq
        ((σ.map (extractionFirst.{u} 1) (extractionLast.{u} 1)).app
          (op (SimplexCategory.mk 1)) (extractionPathSimplex 1)) h := by
      dsimp only [h, rightMappingSpaceRawExtraction]
      exact (eqToHom_app_heq _ _ _).symm
    apply eq_of_heq
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact (eqToHom_app_heq _ _ _).trans (hL.trans hR.symm)
  apply CategoryTheory.EnrichedFunctor.ext SSet hobj
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  fin_cases i <;> fin_cases j
  · change τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleZero.{u} ≫ eqToHom _ =
      σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleZero.{u}
    have : IsIso (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.triangleZero.{u}) :=
      (CoherentNervePathFiltration.Path.thickPathSelfEIdIso _).isIso_hom
    apply (cancel_epi (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.triangleZero.{u})).1
    rw [← Category.assoc, τ.map_id, σ.map_id]
    exact eId_comp_eqToHom_eq_eId C (hobj CoherentNerveHomotopyInverse.triangleZero.{u})
  · change τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleOne.{u} ≫ eqToHom _ =
      σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
        CoherentNerveHomotopyInverse.triangleOne.{u}
    apply subsingleton_path_nerve_ext p01
    apply eq_of_heq
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact (eqToHom_app_heq _ _ _).trans (h01_τ.trans h01_σ.symm)
  · exact h02_eq
  · ext U x
    exact ((by decide : ¬ (ULift.up (1 : Fin 3) : ExtractionOrdinal.{u} 1) ≤ ULift.up 0)
      (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
  · change τ.map CoherentNerveHomotopyInverse.triangleOne.{u}
        CoherentNerveHomotopyInverse.triangleOne.{u} ≫ eqToHom _ =
      σ.map CoherentNerveHomotopyInverse.triangleOne.{u}
        CoherentNerveHomotopyInverse.triangleOne.{u}
    have : IsIso (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.triangleOne.{u}) :=
      (CoherentNervePathFiltration.Path.thickPathSelfEIdIso _).isIso_hom
    apply (cancel_epi (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.triangleOne.{u})).1
    rw [← Category.assoc, τ.map_id, σ.map_id]
    exact eId_comp_eqToHom_eq_eId C (hobj CoherentNerveHomotopyInverse.triangleOne.{u})
  · change τ.map CoherentNerveHomotopyInverse.triangleOne.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u} ≫ eqToHom _ =
      σ.map CoherentNerveHomotopyInverse.triangleOne.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u}
    apply subsingleton_path_nerve_ext p12
    have hcomp_σ :
        HEq
          ((σ.map CoherentNerveHomotopyInverse.triangleOne.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0)) p12)
          ((σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0))
            ((CategoryTheory.eComp SSet
              CoherentNerveHomotopyInverse.triangleZero.{u}
              CoherentNerveHomotopyInverse.triangleOne.{u}
              CoherentNerveHomotopyInverse.triangleTwo.{u}).app
                (op (SimplexCategory.mk 0)) (p01, p12))) := by
      have hc := congrArg
        (fun k ↦ k.app (op (SimplexCategory.mk 0)) (p01, p12))
        (σ.map_comp
          CoherentNerveHomotopyInverse.triangleZero.{u}
          CoherentNerveHomotopyInverse.triangleOne.{u}
          CoherentNerveHomotopyInverse.triangleTwo.{u})
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
      rw [hc]
      exact (eComp_eId_app_zero_heq C h0 h1 _ _ h01_σ).symm
    have hcomp_τ :
        HEq
          ((τ.map CoherentNerveHomotopyInverse.triangleOne.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0)) p12)
          ((τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0))
            ((CategoryTheory.eComp SSet
              CoherentNerveHomotopyInverse.triangleZero.{u}
              CoherentNerveHomotopyInverse.triangleOne.{u}
              CoherentNerveHomotopyInverse.triangleTwo.{u}).app
                (op (SimplexCategory.mk 0)) (p01, p12))) := by
      have hc := congrArg
        (fun k ↦ k.app (op (SimplexCategory.mk 0)) (p01, p12))
        (τ.map_comp
          CoherentNerveHomotopyInverse.triangleZero.{u}
          CoherentNerveHomotopyInverse.triangleOne.{u}
          CoherentNerveHomotopyInverse.triangleTwo.{u})
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
      rw [hc]
      have hτ0 : τ.obj CoherentNerveHomotopyInverse.triangleZero.{u} = X := rfl
      have hτ1 : τ.obj CoherentNerveHomotopyInverse.triangleOne.{u} = X := rfl
      have hτ2 : τ.obj CoherentNerveHomotopyInverse.triangleTwo.{u} = Y := rfl
      have he :
          (CategoryTheory.eComp SSet (τ.obj CoherentNerveHomotopyInverse.triangleZero.{u})
            (τ.obj CoherentNerveHomotopyInverse.triangleOne.{u})
            (τ.obj CoherentNerveHomotopyInverse.triangleTwo.{u})).app (op (SimplexCategory.mk 0))
            ((τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
              CoherentNerveHomotopyInverse.triangleOne.{u}).app (op (SimplexCategory.mk 0)) p01,
             (τ.map CoherentNerveHomotopyInverse.triangleOne.{u}
              CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0)) p12) =
          (τ.map CoherentNerveHomotopyInverse.triangleOne.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0)) p12 := by
        have he01 : (τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
            CoherentNerveHomotopyInverse.triangleOne.{u}).app (op (SimplexCategory.mk 0)) p01 =
          (CategoryTheory.eId SSet X).app (op (SimplexCategory.mk 0)) PUnit.unit :=
          eq_of_heq h01_τ
        change (CategoryTheory.eComp SSet X X Y).app (op (SimplexCategory.mk 0))
          ((τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
            CoherentNerveHomotopyInverse.triangleOne.{u}).app (op (SimplexCategory.mk 0)) p01,
           (τ.map CoherentNerveHomotopyInverse.triangleOne.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0)) p12) = _
        rw [he01]
        exact eComp_eId_app_zero C _
      exact heq_of_eq he.symm
    have h02_val :
        HEq
          ((τ.map CoherentNerveHomotopyInverse.triangleZero.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0))
            ((CategoryTheory.eComp SSet
              CoherentNerveHomotopyInverse.triangleZero.{u}
              CoherentNerveHomotopyInverse.triangleOne.{u}
              CoherentNerveHomotopyInverse.triangleTwo.{u}).app
                (op (SimplexCategory.mk 0)) (p01, p12)))
          ((σ.map CoherentNerveHomotopyInverse.triangleZero.{u}
            CoherentNerveHomotopyInverse.triangleTwo.{u}).app (op (SimplexCategory.mk 0))
            ((CategoryTheory.eComp SSet
              CoherentNerveHomotopyInverse.triangleZero.{u}
              CoherentNerveHomotopyInverse.triangleOne.{u}
              CoherentNerveHomotopyInverse.triangleTwo.{u}).app
                (op (SimplexCategory.mk 0)) (p01, p12))) := by
      have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h02_eq (op (SimplexCategory.mk 0)))
        ((CategoryTheory.eComp SSet
          CoherentNerveHomotopyInverse.triangleZero.{u}
          CoherentNerveHomotopyInverse.triangleOne.{u}
          CoherentNerveHomotopyInverse.triangleTwo.{u}).app
            (op (SimplexCategory.mk 0)) (p01, p12))
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hv
      rw [← hv]
      exact (eqToHom_app_heq _ _ _).symm
    apply eq_of_heq
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact (eqToHom_app_heq _ _ _).trans (hcomp_τ.trans (h02_val.trans hcomp_σ.symm))
  · ext U x
    exact ((by decide : ¬ (ULift.up (2 : Fin 3) : ExtractionOrdinal.{u} 1) ≤ ULift.up 0)
      (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
  · ext U x
    exact ((by decide : ¬ (ULift.up (2 : Fin 3) : ExtractionOrdinal.{u} 1) ≤ ULift.up 1)
      (CategoryTheory.SimplicialThickening.Path.le (x.obj 0))).elim
  · change τ.map CoherentNerveHomotopyInverse.triangleTwo.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u} ≫ eqToHom _ =
      σ.map CoherentNerveHomotopyInverse.triangleTwo.{u}
        CoherentNerveHomotopyInverse.triangleTwo.{u}
    have : IsIso (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.triangleTwo.{u}) :=
      (CoherentNervePathFiltration.Path.thickPathSelfEIdIso _).isIso_hom
    apply (cancel_epi (CategoryTheory.eId SSet CoherentNerveHomotopyInverse.triangleTwo.{u})).1
    rw [← Category.assoc, τ.map_id, σ.map_id]
    exact eId_comp_eqToHom_eq_eId C (hobj CoherentNerveHomotopyInverse.triangleTwo.{u})

/-- At dimension `1`, `coherentArrowRightMappingSpaceMap C` is bijective. -/
theorem coherentArrowRightMappingSpaceMap_app_one_bijective {X Y : C} :
    Function.Bijective
      ((coherentArrowRightMappingSpaceMap C (X := X) (Y := Y)).app
        (op (SimplexCategory.mk 1))) :=
  ⟨(mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app _).1 (coherentArrowRightMappingSpaceMap_mono C) _),
    coherentArrowRightMappingSpaceMap_app_one_surjective C⟩

end RightMappingSpaceLowDim

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
