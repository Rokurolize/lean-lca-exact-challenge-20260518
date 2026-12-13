import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLeftRoofFactorization
import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceCalculusOfFractions
import LeanLCAExactChallenge.Infinity.MetrizableDGChainHomotopyLocalization

/-!
# Unconditional Saturation of `directDGQCatEdgeMarking` and Gap 1 `hIncl` Closure

This module closes the saturation and first-stage inclusion (`hIncl`) obligations from
`MetrizableDGUnderSliceLeftRoofFactorization` unconditionally for the direct-DG localization
`directDGCoherentNerveToLocalizedQCatMap : directDGHomotopyCoherentNerveQCat ⟶
directDGEquivalenceForcingQCat`:

1. **Section 1 (`DirectDGMarkingSaturation`)**:
   - Generalizes `homotopyEquiv_retract_biprod_coneId` to arbitrary homotopy retracts
     (`homotopyRetract_retract_biprod_coneId`), proving that
     `exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}` is closed under retracts in
     `HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)` (i.e. it is a thick triangulated
     subcategory).
   - Proves that `(exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}).trW` is
     **saturated**: if `u` becomes an isomorphism in the Verdier localization
     `trW.Localization`, then `trW u` holds (`exactAcyclicWithCyclesHomotopyIsoClosure_trW_saturated`).
   - Factors the Verdier localization functor through
     `SSet.hoFunctor.obj directDGEquivalenceForcingQCat.obj` via
     `chainHomotopyLocalizationToDirectDG_hoFunctor_isEquivalence` and
     `directDGEquivalenceForcingMappingLocalizationProperty_direct`, proving unconditionally that
     `directDGQCatEdgeMarking = saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap`
     (`directDGQCatEdgeMarking_eq_saturatedEdgeMarking`).
   - Deduces unconditionally that `directDGQCatEdgeMarking` contains equivalences, has 2-of-3,
     is arrow-replete, and makes both `underSliceLeftRoofRightEval` and
     `overSliceRightRoofLeftEval` `QCatIsofibration`s with marking-reflecting comparison maps.

2. **Section 2 (`UnconditionalGap1InclusionClosure`)**:
   - Discharges `hIncl` unconditionally (`directDG_underSliceLeftRoofInclOfLe_isWLocalizationEquivalence`),
     eliminating the `hIncl` hypothesis from
     `directDG_edgeSourceFiberMap_mappingLocalization_of_saturated_leftRoof_factorization` to give
     `directDG_edgeSourceFiberMap_mappingLocalization_of_underSliceLeftRoofToRightPullback`.
   - Proves the dual over-slice `directDG_overSliceRightRoofPullback_exists_markedEdge_to_image`
     and `directDG_edgeTargetFiberMap_mappingLocalization_of_overSliceRightRoofToLeftPullback`.
-/

namespace LeanLCAExactChallenge
namespace Infinity
namespace UnderSliceLeftRoofClosure

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
open Opposite Simplicial
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFactorization
open LeanLCAExactChallenge.Infinity.UnderSliceCalculusOfFractions

/-! ## Section 1: Unconditional Saturation of `directDGQCatEdgeMarking` -/

section DirectDGMarkingSaturation

/-- For any homotopy retract `s : L ⟶ K`, `r : K ⟶ L` with `Homotopy (s ≫ r) (𝟙 L)`, `L` is a
strict retract of `K ⊞ coneId L` in `CochainComplex MetrizableLCA.{u} ℤ`. -/
theorem homotopyRetract_retract_biprod_coneId {K L : CochainComplex MetrizableLCA.{u} ℤ}
    (s₀ : L ⟶ K) (r₀ : K ⟶ L) (h : Homotopy (s₀ ≫ r₀) (𝟙 L)) :
    ∃ (s : L ⟶ K ⊞ coneId L) (r : K ⊞ coneId L ⟶ L), s ≫ r = 𝟙 L := by
  let α₂ : L ⟶ coneId L :=
    { f := fun i ↦
        Limits.biprod.lift
          (L.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ L.d (i - 1) i)
          (h.hom i (i - 1))
      comm' := fun i j hij ↦ by
        have hij' : i + 1 = j := hij
        subst hij'
        dsimp only [coneId]
        simp only [↓reduceDIte]
        have hsub : i + 1 - 1 = i := by omega
        apply Limits.biprod.hom_ext
        · simp only [Category.assoc, Limits.biprod.lift_fst, Limits.biprod.lift_desc,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
            Preadditive.neg_comp, Limits.biprod.inl_fst, Limits.biprod.inr_fst,
            Limits.comp_zero, Limits.zero_comp, neg_zero, add_zero, zero_add,
            Category.comp_id, L.d_comp_d_assoc]
          have hh_d : ∀ k (hk : k = i),
              h.hom (i + 1) k ≫ L.d k (i + 1) = h.hom (i + 1) i ≫ L.d i (i + 1) := by
            rintro _ rfl; rfl
          rw [hh_d _ hsub]
        · simp only [Category.assoc, Limits.biprod.lift_snd, Limits.biprod.lift_desc,
            Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_neg,
            Preadditive.neg_comp, Limits.biprod.inl_snd, Limits.biprod.inr_snd,
            Limits.comp_zero, zero_add, add_zero, Category.comp_id]
          have hd_eq : ∀ k (hk : k = i),
              L.d (i - 1) k = L.d (i - 1) i ≫ eqToHom (congrArg L.X hk.symm) := by
            rintro _ rfl; simp
          have hh_eq : ∀ k (hk : k = i),
              h.hom (i + 1) k = h.hom (i + 1) i ≫ eqToHom (congrArg L.X hk.symm) := by
            rintro _ rfl; simp
          rw [hd_eq _ hsub, hh_eq _ hsub]
          rw [add_neg_cancel_right] }
  let β₂ : coneId L ⟶ L :=
    { f := fun i ↦ (Limits.biprod.fst : L.X i ⊞ L.X (i - 1) ⟶ L.X i)
      comm' := fun i j hij ↦ by
        have hij' : i + 1 = j := hij
        subst hij'
        dsimp only [coneId]
        simp only [↓reduceDIte]
        apply Limits.biprod.hom_ext'
        · rw [Limits.biprod.inl_desc_assoc, Preadditive.add_comp, Category.assoc,
            Category.assoc, Limits.biprod.inl_fst, Limits.biprod.inr_fst,
            Category.comp_id, Limits.comp_zero, add_zero, Limits.biprod.inl_fst_assoc]
        · rw [Limits.biprod.inr_desc_assoc, Preadditive.neg_comp, Category.assoc,
            Limits.biprod.inr_fst, Limits.comp_zero, neg_zero, Limits.biprod.inr_fst_assoc,
            Limits.zero_comp] }
  let s : L ⟶ K ⊞ coneId L := Limits.biprod.lift s₀ (-α₂)
  let r : K ⊞ coneId L ⟶ L := Limits.biprod.desc r₀ β₂
  refine ⟨s, r, ?_⟩
  ext i
  have hcomp : (s ≫ r).f i = (s₀ ≫ r₀).f i - (α₂ ≫ β₂).f i := by
    have hsr : s ≫ r = s₀ ≫ r₀ - α₂ ≫ β₂ := by
      dsimp only [s, r]
      rw [Limits.biprod.lift_desc, Preadditive.neg_comp, sub_eq_add_neg]
    exact congrArg (fun φ : L ⟶ L ↦ φ.f i) hsr
  rw [hcomp]
  have hαβ : (α₂ ≫ β₂).f i =
      L.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ L.d (i - 1) i := by
    change Limits.biprod.lift _ _ ≫ Limits.biprod.fst = _
    rw [Limits.biprod.lift_fst]
  rw [hαβ]
  have hcomm := h.comm i
  have hrel1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
  have hrel0 : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
  rw [dNext_eq _ hrel1, prevD_eq _ hrel0] at hcomm
  simp only [HomologicalComplex.id_f] at hcomm ⊢
  rw [hcomm]
  abel_nf

/-- `exactAcyclicWithCycles` is closed under homotopy retracts. -/
theorem exactAcyclicWithCycles_of_homotopyRetract {K L : CochainComplex MetrizableLCA.{u} ℤ}
    (s₀ : L ⟶ K) (r₀ : K ⟶ L) (h : Homotopy (s₀ ≫ r₀) (𝟙 L))
    (hK : exactAcyclicWithCycles MetrizableLCA.{u} K) :
    exactAcyclicWithCycles MetrizableLCA.{u} L := by
  obtain ⟨s, r, hsr⟩ := homotopyRetract_retract_biprod_coneId s₀ r₀ h
  have hM : exactAcyclicWithCycles MetrizableLCA.{u} (K ⊞ coneId L) :=
    MetrizableLCA.exactAcyclicWithCycles_biprod K (coneId L) hK (exactAcyclicWithCycles_coneId L)
  exact exactAcyclicWithCycles_of_retract s r hsr hM

/-- `exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0}` is closed under retracts in
`HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)` (thickness). -/
theorem exactAcyclicWithCyclesHomotopyObject_of_retract
    {X Y : HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)}
    (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X)
    (hY : exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0} Y) :
    exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0} X := by
  let K : CochainComplex MetrizableLCA.{0} ℤ := X.as
  let L : CochainComplex MetrizableLCA.{0} ℤ := Y.as
  have hX : (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).obj K = X := rfl
  have hY' : (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).obj L = Y := rfl
  obtain ⟨s₀, hs₀⟩ := (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map_surjective
    (eqToHom hX ≫ s ≫ eqToHom hY'.symm)
  obtain ⟨r₀, hr₀⟩ := (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map_surjective
    (eqToHom hY' ≫ r ≫ eqToHom hX.symm)
  have hsr' : (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map (s₀ ≫ r₀) =
      (HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map (𝟙 K) := by
    rw [CategoryTheory.Functor.map_comp, hs₀, hr₀, CategoryTheory.Functor.map_id]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc s r, hsr, Category.id_comp, eqToHom_trans, eqToHom_refl]
  have h : Homotopy (s₀ ≫ r₀) (𝟙 K) :=
    HomotopyCategory.homotopyOfEq _ _ hsr'
  rw [← hY'] at hY
  rw [← hX]
  rw [exactAcyclicWithCyclesHomotopyObject_quotient_obj_iff] at hY ⊢
  exact exactAcyclicWithCycles_of_homotopyRetract s₀ r₀ h hY

/-- `exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}` is closed under retracts in
`HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)`. -/
theorem exactAcyclicWithCyclesHomotopyIsoClosure_of_retract
    {X Y : HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)}
    (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X)
    (hY : exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0} Y) :
    exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0} X := by
  have hEq : exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0} =
      exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0} :=
    ObjectProperty.isoClosure_eq_self (P := exactAcyclicWithCyclesHomotopyObject MetrizableLCA.{0})
  rw [hEq] at hY ⊢
  exact exactAcyclicWithCyclesHomotopyObject_of_retract s r hsr hY

/-- **Saturation of the Verdier weak-equivalence class `trW`**:
in `HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)`, any morphism `u` whose image in
the Verdier localization `(exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}).trW.Localization`
is an isomorphism already belongs to `trW`. -/
theorem exactAcyclicWithCyclesHomotopyIsoClosure_trW_saturated
    {X Y : HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)}
    (u : X ⟶ Y)
    (hIso : IsIso ((exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}).trW.Q.map u)) :
    (exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}).trW u := by
  let P := exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}
  have : P.IsTriangulatedClosed₂ :=
    metrizableExactAcyclicWithCyclesHomotopyIsoClosure_isTriangulatedClosed2_direct
  have : P.IsTriangulated :=
    exactAcyclicWithCyclesHomotopyIsoClosure_isTriangulated_of_isTriangulatedClosed2
      MetrizableLCA.{0}
  have : P.trW.HasLeftCalculusOfFractions :=
    exactAcyclicWithCyclesHomotopyIsoClosure_trW_hasLeftCalculusOfFractions_of_closed2
      MetrizableLCA.{0}
  obtain ⟨Z, v, w, hT⟩ := Pretriangulated.distinguished_cocone_triangle u
  have hQT : P.trW.Q.mapTriangle.obj (Pretriangulated.Triangle.mk u v w) ∈
      Pretriangulated.distinguishedTriangles :=
    P.trW.Q.map_distinguished _ hT
  have hZeroQZ : Limits.IsZero (P.trW.Q.obj Z) :=
    Pretriangulated.Triangle.isZero₃_of_isIso₁ _ hQT hIso
  have hMapEq : P.trW.Q.map (𝟙 Z) = P.trW.Q.map (0 : Z ⟶ Z) :=
    hZeroQZ.eq_of_src _ _
  obtain ⟨Z', s, hsW, hsEq⟩ :=
    (MorphismProperty.map_eq_iff_postcomp P.trW.Q P.trW (𝟙 Z) (0 : Z ⟶ Z)).1 hMapEq
  simp only [Category.id_comp, Limits.zero_comp] at hsEq
  obtain ⟨W, g, h, hTs, hPW⟩ := hsW
  have hBin := Pretriangulated.binaryProductTriangle_distinguished Z' (Z⟦(1 : ℤ)⟧)
  have hInv := Pretriangulated.inv_rot_of_distTriang _ hBin
  let eZ : Z ≅ (Z⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ :=
    ((shiftFunctorCompIsoId (HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ))
      (1 : ℤ) (-1 : ℤ) (by omega)).app Z).symm
  rw [hsEq] at hTs
  have hIsoCone :
      Pretriangulated.Triangle.mk (0 : Z ⟶ Z') g h ≅
        (Pretriangulated.binaryProductTriangle Z' (Z⟦(1 : ℤ)⟧)).invRotate :=
    Pretriangulated.isoTriangleOfIso₁₂ _ _ hTs hInv eZ (Iso.refl Z') (by
      simp [Pretriangulated.binaryProductTriangle, Pretriangulated.Triangle.invRotate])
  let hIsoW : W ≅ Z' ⨯ Z⟦(1 : ℤ)⟧ :=
    { hom := hIsoCone.hom.hom₃
      inv := hIsoCone.inv.hom₃
      hom_inv_id := congrArg Pretriangulated.TriangleMorphism.hom₃ hIsoCone.hom_inv_id
      inv_hom_id := congrArg Pretriangulated.TriangleMorphism.hom₃ hIsoCone.inv_hom_id }
  have hPZ1 : P (Z⟦(1 : ℤ)⟧) :=
    exactAcyclicWithCyclesHomotopyIsoClosure_of_retract
      (Limits.prod.lift 0 (𝟙 (Z⟦(1 : ℤ)⟧)) ≫ hIsoW.inv)
      (hIsoW.hom ≫ Limits.prod.snd)
      (by simp [Category.assoc, hIsoW.inv_hom_id_assoc])
      hPW
  have hPZ : P Z := by
    have hZshift : P ((Z⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) := P.le_shift (-1) _ hPZ1
    exact P.prop_of_iso eZ.symm hZshift
  exact ⟨Z, v, w, hT, hPZ⟩

/-- Helper: two edges with the same underlying 1-simplex have equal `Arrow.mk (edgeHomotopyClass _)`. -/
private lemma arrowMk_edgeHomotopyClass_of_edge_eq {X : SSet.{1}}
    {a₁ b₁ a₂ b₂ : X _⦋0⦌} (e₁ : SSet.Edge a₁ b₁) (e₂ : SSet.Edge a₂ b₂)
    (h : e₁.edge = e₂.edge) :
    Arrow.mk (edgeHomotopyClass e₁) = Arrow.mk (edgeHomotopyClass e₂) := by
  have ha : a₁ = a₂ := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hb : b₁ = b₂ := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst ha; subst hb
  have he : e₁ = e₂ := SSet.Edge.ext h
  subst he; rfl

/-- Helper: `metrizableComplexNerveHomotopyToComplexFunctor ⋙ homotopyQuotient` inverts
`markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking`. -/
private theorem complexNerveHoToHomotopyCategory_inverts :
    (markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking).IsInvertedBy
      (metrizableComplexNerveHomotopyToComplexFunctor ⋙
        BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}) := by
  let F := metrizableComplexNerveHomotopyToComplexFunctor ⋙
    BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}
  change (markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking).IsInvertedBy F
  intro X Y φ hφ
  obtain ⟨e, he, hEq⟩ := hφ
  obtain ⟨K, L, f, hf, rfl⟩ := he
  have hIsoF : IsIso ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f) := by
    obtain ⟨eH, heH⟩ := hf
    change IsIso ((HomotopyCategory.quotient MetrizableLCA.{0} (ComplexShape.up ℤ)).map
      ((BoundedComplexCategory.ι MetrizableLCA.{0}).map f))
    rw [← heH]
    exact (HomotopyCategory.isoOfHomotopyEquiv eH).isIso_hom
  have hφEq : Arrow.mk (F.map φ) = Arrow.mk (F.map (edgeHomotopyClass (CategoryTheory.nerve.edgeMk f))) := by
    have h0 : Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' (CategoryTheory.nerve.edgeMk f).edge)) =
        Arrow.mk (edgeHomotopyClass (CategoryTheory.nerve.edgeMk f)) :=
      arrowMk_edgeHomotopyClass_of_edge_eq _ _ rfl
    exact congrArg (fun a : Arrow _ ↦ F.mapArrow.obj a) (hEq.trans h0)
  have hmapEq : F.map (edgeHomotopyClass (CategoryTheory.nerve.edgeMk f)) =
      (BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f := by
    change (BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map
      (metrizableComplexNerveHomotopyToComplexFunctor.map
        (edgeHomotopyClass (CategoryTheory.nerve.edgeMk f))) = _
    exact congrArg _ (metrizableComplexNerveHomotopyToComplexFunctor_map_edgeMk f)
  have hIsoMk : IsIso (F.map (edgeHomotopyClass (CategoryTheory.nerve.edgeMk f))) := by
    rw [hmapEq]; exact hIsoF
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (eqToIso hφEq)).2 hIsoMk

/-- Functor `SSet.hoFunctor.obj directDGHomotopyCoherentNerve ⥤
HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ)` induced by
`chainHomotopyLocalizationToDirectDG_hoFunctor_isEquivalence`. -/
noncomputable def directDGCoherentHoToHomotopyCategory :
    SSet.hoFunctor.obj directDGHomotopyCoherentNerve ⥤
      HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ) := by
  let W₀ := markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking
  haveI : (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor.IsLocalization W₀ :=
    mappingLocalizationHomotopyFunctor_isLocalization
      chainHomotopyLocalization_mappingLocalizationProperty
  let lift₀ : SSet.hoFunctor.obj chainHomotopyLocalizationQCat.obj ⥤
      HomotopyCategory MetrizableLCA.{0} (ComplexShape.up ℤ) :=
    Localization.lift
      (metrizableComplexNerveHomotopyToComplexFunctor ⋙
        BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0})
      complexNerveHoToHomotopyCategory_inverts
      (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor
  haveI : (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.IsEquivalence :=
    chainHomotopyLocalizationToDirectDG_hoFunctor_isEquivalence
  exact (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.inv ⋙ lift₀

/-- Natural isomorphism identifying `directDGCoherentHomotopyFunctor ⋙
directDGCoherentHoToHomotopyCategory` with `BoundedComplexCategory.homotopyQuotient`. -/
noncomputable def directDGCoherentHomotopyFunctor_comp_toHomotopyCategory_iso :
    directDGCoherentHomotopyFunctor ⋙ directDGCoherentHoToHomotopyCategory ≅
      BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0} := by
  let W₀ := markedHomotopyMorphismProperty chainHomotopyEquivalenceEdgeMarking
  haveI : (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor.IsLocalization W₀ :=
    mappingLocalizationHomotopyFunctor_isLocalization
      chainHomotopyLocalization_mappingLocalizationProperty
  haveI : (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.IsEquivalence :=
    chainHomotopyLocalizationToDirectDG_hoFunctor_isEquivalence
  let eToDG := (SSet.hoFunctor.map chainHomotopyLocalizationToDirectDGQCatMap.hom).toFunctor.asEquivalence
  let lift₀ := Localization.lift
      (metrizableComplexNerveHomotopyToComplexFunctor ⋙
        BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0})
      complexNerveHoToHomotopyCategory_inverts
      (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor
  have hFacLift : (SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor ⋙ lift₀ ≅
      metrizableComplexNerveHomotopyToComplexFunctor ⋙
        BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0} :=
    Localization.fac _ complexNerveHoToHomotopyCategory_inverts _
  have hTri : directDGCoherentHomotopyFunctor =
      chainHomotopyLocalizationHoFunctor ⋙ eToDG.functor := by
    have h1 : directDGCoherentHomotopyFunctor =
        metrizableComplexToNerveHomotopyFunctor ⋙
          (SSet.hoFunctor.map metrizableComplexNerveToDirectDGHomotopyCoherentNerve).toFunctor := by
      apply CategoryTheory.Functor.ext
      · intro K L f
        simp only [Functor.comp_map]
        rfl
      · intro K
        rfl
    rw [h1, ← chainHomotopyLocalizationToDirectDG_triangle]
    change metrizableComplexToNerveHomotopyFunctor ⋙
        (SSet.hoFunctor.map (chainHomotopyLocalizationMap ≫
          chainHomotopyLocalizationToDirectDGQCatMap.hom)).toFunctor = _
    rw [CategoryTheory.Functor.map_comp]
    rfl
  calc
    directDGCoherentHomotopyFunctor ⋙ directDGCoherentHoToHomotopyCategory
        ≅ (chainHomotopyLocalizationHoFunctor ⋙ eToDG.functor) ⋙ (eToDG.inverse ⋙ lift₀) :=
          eqToIso (by rw [hTri]; rfl)
    _ ≅ chainHomotopyLocalizationHoFunctor ⋙ ((eToDG.functor ⋙ eToDG.inverse) ⋙ lift₀) :=
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
    _ ≅ chainHomotopyLocalizationHoFunctor ⋙ (𝟭 _ ⋙ lift₀) :=
          Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight eToDG.unitIso.symm _)
    _ ≅ metrizableComplexToNerveHomotopyFunctor ⋙
          ((SSet.hoFunctor.map chainHomotopyLocalizationMap).toFunctor ⋙ lift₀) :=
          Functor.isoWhiskerLeft _ (Functor.leftUnitor _) ≪≫ Functor.associator _ _ _
    _ ≅ metrizableComplexToNerveHomotopyFunctor ⋙
          (metrizableComplexNerveHomotopyToComplexFunctor ⋙
            BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}) :=
          Functor.isoWhiskerLeft _ hFacLift
    _ ≅ (metrizableComplexToNerveHomotopyFunctor ⋙
          metrizableComplexNerveHomotopyToComplexFunctor) ⋙
          BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0} :=
          (Functor.associator _ _ _).symm
    _ ≅ BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0} :=
          Functor.isoWhiskerRight (eqToIso metrizableComplexToNerveHomotopyFunctor_comp_evaluation) _
            ≪≫ Functor.leftUnitor _

/-- For any 1-simplex `α : (nerve DirectDGSimplicialCategory) _⦋1⦌`, the image of `α` in
`SSet.hoFunctor.obj directDGHomotopyCoherentNerve` is isomorphic in `Arrow _` to
`directDGCoherentHomotopyFunctor.map (directDGToComplexFunctor.map α.hom)`. -/
noncomputable def directDGOrdinaryEdge_arrowIso_coherentHomotopy
    (α : (nerve DirectDGSimplicialCategory) _⦋1⦌) :
    Arrow.mk (edgeHomotopyClass (SSet.Edge.mk'
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α))) ≅
      Arrow.mk (directDGCoherentHomotopyFunctor.map
        (directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom α))) := by
  let E := directDGSimplicialCategoryOrdinaryEquivalence
  let X : DirectDGSimplicialCategory := α.obj 0
  let Y : DirectDGSimplicialCategory := α.obj 1
  let g : X ⟶ Y := CategoryTheory.ComposableArrows.hom α
  let f : E.functor.obj X ⟶ E.functor.obj Y := E.functor.map g
  have hα_eq : α = (CategoryTheory.nerve.edgeMk g).edge := by
    exact CategoryTheory.ComposableArrows.ext₁ (left := rfl) (right := rfl) (by simp [g])
  have hArr1 : Arrow.mk (edgeHomotopyClass (SSet.Edge.mk'
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α))) =
      Arrow.mk (directDGOrdinaryHomotopyFunctor.map g) := by
    apply arrowMk_edgeHomotopyClass_of_edge_eq
    rw [hα_eq]; rfl
  have hNat : g ≫ E.unitIso.hom.app Y = E.unitIso.hom.app X ≫ E.inverse.map f :=
    E.unitIso.hom.naturality g
  have hArr2 : Arrow.mk (directDGOrdinaryHomotopyFunctor.map g) ≅
      Arrow.mk (directDGOrdinaryHomotopyFunctor.map (E.inverse.map f)) :=
    Arrow.isoMk
      (directDGOrdinaryHomotopyFunctor.mapIso (E.unitIso.app X))
      (directDGOrdinaryHomotopyFunctor.mapIso (E.unitIso.app Y))
      (by
        change directDGOrdinaryHomotopyFunctor.map (E.unitIso.hom.app X) ≫
            directDGOrdinaryHomotopyFunctor.map (E.inverse.map f) =
          directDGOrdinaryHomotopyFunctor.map g ≫
            directDGOrdinaryHomotopyFunctor.map (E.unitIso.hom.app Y)
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hNat])
  have hArr3 : Arrow.mk (directDGOrdinaryHomotopyFunctor.map (E.inverse.map f)) =
      Arrow.mk (directDGCoherentHomotopyFunctor.map f) := by
    change Arrow.mk ((E.inverse ⋙ directDGOrdinaryHomotopyFunctor).map f) = _
    rw [← directDGCoherentHomotopyFunctor_eq_comp]
  exact eqToIso hArr1 ≪≫ hArr2 ≪≫ eqToIso hArr3

/-- **Exact characterization of `saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap`**:
for any edge `e` of `directDGHomotopyCoherentNerveQCat` represented by
`α : (nerve DirectDGSimplicialCategory) _⦋1⦌`, `e` belongs to the saturated marking if and only
if `directDGToComplexFunctor.map α.hom` is a `GeneratedWeakEquivalence`. -/
theorem saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence
    (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌)
    (α : (nerve DirectDGSimplicialCategory) _⦋1⦌)
    (hα : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋1⦌) α = e) :
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked e ↔
      GeneratedWeakEquivalence
        (directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom α)) := by
  let f := directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom α)
  have hIsoArr : Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
      Arrow.mk (directDGCoherentHomotopyFunctor.map f) :=
    eqToIso (by rw [← hα]; rfl) ≪≫ directDGOrdinaryEdge_arrowIso_coherentHomotopy α
  constructor
  · intro hSat
    let P := exactAcyclicWithCyclesHomotopyIsoClosure MetrizableLCA.{0}
    let F : SSet.hoFunctor.obj directDGHomotopyCoherentNerve ⥤ P.trW.Localization :=
      directDGCoherentHoToHomotopyCategory ⋙ P.trW.Q
    have hF_inv : (markedHomotopyMorphismProperty directDGCoherentNerveEdgeMarking).IsInvertedBy F := by
      intro X Y φ hφ
      obtain ⟨e', he', hEq⟩ := hφ
      have hIsoMk : IsIso (F.map (edgeHomotopyClass (SSet.Edge.mk' e'))) := by
        rcases he' with ⟨x, rfl⟩ | ⟨K, L, f', hf', rfl⟩
        · have hArrId : Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' (SSet.Edge.id x).edge)) =
              Arrow.mk (𝟙 (homotopyObject x)) := by
            have h1 := arrowMk_edgeHomotopyClass_of_edge_eq
              (SSet.Edge.mk' (SSet.Edge.id x).edge) (SSet.Edge.id x) rfl
            rw [h1]
            have h2 : edgeHomotopyClass (SSet.Edge.id x) = 𝟙 (homotopyObject x) :=
              SSet.Truncated.HomotopyCategory.homMk_id _
            rw [h2]
          have hFArr : Arrow.mk (F.map (edgeHomotopyClass (SSet.Edge.mk' (SSet.Edge.id x).edge))) =
              Arrow.mk (F.map (𝟙 (homotopyObject x))) :=
            congrArg (fun a : Arrow _ ↦ F.mapArrow.obj a) hArrId
          have hIsoId : IsIso (F.map (𝟙 (homotopyObject x))) := by
            rw [CategoryTheory.Functor.map_id]; infer_instance
          exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (eqToIso hFArr)).2 hIsoId
        · have hNat :=
            directDGCoherentHomotopyFunctor_comp_toHomotopyCategory_iso.hom.naturality f'
          have hIsoQ : IsIso (P.trW.Q.map
              ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f')) := by
            apply Localization.inverts P.trW.Q P.trW
            rw [exactAcyclicWithCyclesHomotopyIsoClosure_trW]
            have hf'' : CorrectedWeakEquivalence f' := by
              rwa [← generatedWeakEquivalence_eq_correctedWeakEquivalence_unconditional]
            change boundedExactWeakEquivalenceWithCycles MetrizableLCA.{0} f' at hf''
            rw [boundedExactWeakEquivalenceWithCycles_eq_exactAcyclicWithCyclesHomotopy_trW_inverseImage_unconditional] at hf''
            exact hf''
          have hCompIso : IsIso ((directDGCoherentHomotopyFunctor ⋙ F).map f') := by
            have hNatQ := congrArg P.trW.Q.map hNat
            simp only [Functor.comp_map, CategoryTheory.Functor.map_comp] at hNatQ
            have hEqF : F.map (directDGCoherentHomotopyFunctor.map f') =
                P.trW.Q.map (directDGCoherentHomotopyFunctor_comp_toHomotopyCategory_iso.hom.app K) ≫
                P.trW.Q.map ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f') ≫
                P.trW.Q.map (directDGCoherentHomotopyFunctor_comp_toHomotopyCategory_iso.inv.app L) := by
              rw [← Category.assoc]
              erw [← hNatQ]
              rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app]
              change F.map (directDGCoherentHomotopyFunctor.map f') =
                F.map (directDGCoherentHomotopyFunctor.map f') ≫ P.trW.Q.map (𝟙 _)
              rw [CategoryTheory.Functor.map_id]
              exact (Category.comp_id _).symm
            change IsIso (F.map (directDGCoherentHomotopyFunctor.map f'))
            rw [hEqF]
            infer_instance
          have hArr0 : Arrow.mk (edgeHomotopyClass (SSet.Edge.mk'
              ((CategoryTheory.nerve.edgeMk f').map
                metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge)) =
              Arrow.mk (directDGCoherentHomotopyFunctor.map f') :=
            arrowMk_edgeHomotopyClass_of_edge_eq _ _ rfl
          have hArrEq : Arrow.mk (F.map (edgeHomotopyClass (SSet.Edge.mk'
              ((CategoryTheory.nerve.edgeMk f').map
                metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge))) =
              Arrow.mk ((directDGCoherentHomotopyFunctor ⋙ F).map f') :=
            congrArg (fun a : Arrow _ ↦ F.mapArrow.obj a) hArr0
          exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (eqToIso hArrEq)).2 hCompIso
      have hφEq : Arrow.mk (F.map φ) = Arrow.mk (F.map (edgeHomotopyClass (SSet.Edge.mk' e'))) :=
        congrArg (fun a : Arrow _ ↦ F.mapArrow.obj a) hEq
      exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (eqToIso hφEq)).2 hIsoMk
    have : (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCat).toFunctor.IsLocalization
        (markedHomotopyMorphismProperty directDGCoherentNerveEdgeMarking) :=
      mappingLocalizationHomotopyFunctor_isLocalization
        directDGEquivalenceForcingMappingLocalizationProperty_direct
    let liftF := Localization.lift F hF_inv
      (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCat).toFunctor
    have hFacF : (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCat).toFunctor ⋙ liftF ≅ F :=
      Localization.fac F hF_inv _
    have hIsoEll : IsIso ((SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCat).toFunctor.map
        (edgeHomotopyClass (SSet.Edge.mk' e))) := by
      have hSat' : EdgeIsEquivalence
          (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCat.app (op ⦋1⦌) e)) := hSat
      exact edgeIsEquivalence_of_edge_eq
        ((SSet.Edge.mk' e).map directDGCoherentNerveToLocalizedQCat)
        (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCat.app (op ⦋1⦌) e))
        rfl hSat'
    have hIsoFe : IsIso (F.map (edgeHomotopyClass (SSet.Edge.mk' e))) := by
      have hNat := hFacF.hom.naturality (edgeHomotopyClass (SSet.Edge.mk' e))
      have hEqF : F.map (edgeHomotopyClass (SSet.Edge.mk' e)) =
          hFacF.inv.app _ ≫
            liftF.map ((SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCat).toFunctor.map
              (edgeHomotopyClass (SSet.Edge.mk' e))) ≫
            hFacF.hom.app _ := by
        change F.map (edgeHomotopyClass (SSet.Edge.mk' e)) =
          hFacF.inv.app _ ≫
            ((SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCat).toFunctor ⋙ liftF).map
              (edgeHomotopyClass (SSet.Edge.mk' e)) ≫
            hFacF.hom.app _
        rw [hNat, Iso.inv_hom_id_app_assoc]
      rw [hEqF]
      infer_instance
    have hIsoFf : IsIso (F.map (directDGCoherentHomotopyFunctor.map f)) :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (F.mapArrow.mapIso hIsoArr)).1 hIsoFe
    have hIsoQ : IsIso (P.trW.Q.map
        ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f)) := by
      have hNat := directDGCoherentHomotopyFunctor_comp_toHomotopyCategory_iso.hom.naturality f
      have hNatQ := congrArg P.trW.Q.map hNat
      simp only [Functor.comp_map, CategoryTheory.Functor.map_comp] at hNatQ
      have hEqQ : P.trW.Q.map ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f) =
          P.trW.Q.map (directDGCoherentHomotopyFunctor_comp_toHomotopyCategory_iso.inv.app _) ≫
          F.map (directDGCoherentHomotopyFunctor.map f) ≫
          P.trW.Q.map (directDGCoherentHomotopyFunctor_comp_toHomotopyCategory_iso.hom.app _) := by
        change _ = _ ≫ P.trW.Q.map (directDGCoherentHoToHomotopyCategory.map
            (directDGCoherentHomotopyFunctor.map f)) ≫ _
        erw [hNatQ]
        rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
        change P.trW.Q.map ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f) =
          P.trW.Q.map (𝟙 _) ≫
            P.trW.Q.map ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f)
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
      rw [hEqQ]
      infer_instance
    have hTrW : P.trW ((BoundedComplexCategory.homotopyQuotient MetrizableLCA.{0}).map f) :=
      exactAcyclicWithCyclesHomotopyIsoClosure_trW_saturated _ hIsoQ
    have hCorr : CorrectedWeakEquivalence f := by
      change boundedExactWeakEquivalenceWithCycles MetrizableLCA.{0} f
      rw [boundedExactWeakEquivalenceWithCycles_eq_exactAcyclicWithCyclesHomotopy_trW_inverseImage_unconditional]
      rwa [← exactAcyclicWithCyclesHomotopyIsoClosure_trW]
    rwa [generatedWeakEquivalence_eq_correctedWeakEquivalence_unconditional]
  · intro hGen
    let e' : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌ :=
      ((CategoryTheory.nerve.edgeMk f).map
        metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge
    have he' : directDGQCatEdgeMarking.marked e' :=
      Or.inr ⟨_, _, f, hGen, rfl⟩
    have hInv : EdgeIsEquivalence
        ((SSet.Edge.mk' e').map directDGCoherentNerveToLocalizedQCatMap.hom) :=
      directDGQCat_invertsMarkedEdges e' he'
    have hArrEq' : Arrow.mk (directDGCoherentHomotopyFunctor.map f) =
        Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e')) :=
      arrowMk_edgeHomotopyClass_of_edge_eq _ _ rfl
    have hIsoMap :
        Arrow.mk ((SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.map
            (edgeHomotopyClass (SSet.Edge.mk' e))) ≅
          Arrow.mk ((SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.map
            (edgeHomotopyClass (SSet.Edge.mk' e'))) :=
      (SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.mapArrow.mapIso
        (hIsoArr ≪≫ eqToIso hArrEq')
    have hIsoMapped : IsIso
        ((SSet.hoFunctor.map directDGCoherentNerveToLocalizedQCatMap.hom).toFunctor.map
          (edgeHomotopyClass (SSet.Edge.mk' e))) :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff hIsoMap).2 hInv
    exact edgeIsEquivalence_of_edge_eq
      (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋1⦌) e))
      ((SSet.Edge.mk' e).map directDGCoherentNerveToLocalizedQCatMap.hom)
      rfl hIsoMapped

/-- Every edge in `saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap` is isomorphic
in `Arrow (SSet.hoFunctor.obj directDGHomotopyCoherentNerve)` to a `directDGQCatEdgeMarking`-marked
edge. -/
theorem saturatedEdgeMarking_directDG_exists_marked_arrowIso
    (e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌)
    (he : (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked e) :
    ∃ e' : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌,
      directDGQCatEdgeMarking.marked e' ∧
        Nonempty (Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e)) ≅
          Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e'))) := by
  obtain ⟨α, hα⟩ :=
    ordinaryNerveToSimplicialNerve_edge_surjective DirectDGSimplicialCategory e
  have hGen : GeneratedWeakEquivalence
      (directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom α)) :=
    (saturatedEdgeMarking_directDG_iff_generatedWeakEquivalence e α hα).1 he
  let f := directDGToComplexFunctor.map (CategoryTheory.ComposableArrows.hom α)
  let e' : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk f).map
      metrizableComplexNerveToDirectDGHomotopyCoherentNerve).edge
  refine ⟨e', Or.inr ⟨_, _, f, hGen, rfl⟩, ⟨?_⟩⟩
  have hArrEq' : Arrow.mk (directDGCoherentHomotopyFunctor.map f) =
      Arrow.mk (edgeHomotopyClass (SSet.Edge.mk' e')) :=
    arrowMk_edgeHomotopyClass_of_edge_eq _ _ rfl
  exact eqToIso (by rw [← hα]; rfl) ≪≫ directDGOrdinaryEdge_arrowIso_coherentHomotopy α ≪≫
    eqToIso hArrEq'

end DirectDGMarkingSaturation

/-! ## Section 2: Unconditional Saturated Direct-DG Marking Properties -/

section DirectDGSaturatedMarkingProperties

/-- Unconditional: `saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap` contains all
equivalences. -/
theorem directDG_saturatedEdgeMarking_contains_equiv :
    ∀ e : directDGHomotopyCoherentNerveQCat.obj _⦋1⦌,
      EdgeIsEquivalence (SSet.Edge.mk' e) →
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap).marked e :=
  saturatedEdgeMarking_contains_equiv directDGCoherentNerveToLocalizedQCatMap

/-- Unconditional: `saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap` satisfies
2-of-3. -/
theorem directDG_saturatedEdgeMarking_twoOfThree :
    EdgeMarkingHasTwoOfThree
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) :=
  saturatedEdgeMarking_twoOfThree directDGCoherentNerveToLocalizedQCatMap

/-- Unconditional: `saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap` is
arrow-replete. -/
theorem directDG_saturatedEdgeMarking_arrowReplete :
    letI : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    EdgeMarkingArrowReplete
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) :=
  saturatedEdgeMarking_arrowReplete directDGCoherentNerveToLocalizedQCatMap

/-- Unconditional: `underSliceLeftRoofRightEval` at the saturated direct-DG marking is a
`QCatIsofibration`. -/
theorem directDG_saturated_underSliceLeftRoofRightEval_qcatIsofibration
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    QCatIsofibration (underSliceLeftRoofRightEval directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) :=
  underSliceLeftRoofRightEval_qcatIsofibration_of_replete
    directDGHomotopyCoherentNerveQCat
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    directDG_saturatedEdgeMarking_arrowReplete x

/-- Unconditional: `overSliceRightRoofLeftEval` at the saturated direct-DG marking is a
`QCatIsofibration`. -/
theorem directDG_saturated_overSliceRightRoofLeftEval_qcatIsofibration
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    QCatIsofibration (overSliceRightRoofLeftEval directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) :=
  overSliceRightRoofLeftEval_qcatIsofibration_of_replete
    directDGHomotopyCoherentNerveQCat
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    directDG_saturatedEdgeMarking_arrowReplete x

/-- Unconditional: `underSliceLeftRoofToRightPullback` at the saturated direct-DG marking
reflects markings. -/
theorem directDG_saturated_underSliceLeftRoofToRightPullback_reflectsMarking
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (e : (underSliceLeftRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋1⦌) :
    (underSliceLeftRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).marked
      ((underSliceLeftRoofToRightPullback directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (fun e' he' ↦ edgeIsEquivalence_of_edge_eq
          ((SSet.Edge.mk' e').map directDGCoherentNerveToLocalizedQCatMap.hom)
          (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋1⦌) e'))
          rfl he') x).app
          (op ⦋1⦌) e) ↔
      (underSliceLeftRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).marked e :=
  underSliceLeftRoofToRightPullback_reflectsMarking_of_twoOfThree
    directDGCoherentNerveToLocalizedQCatMap
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    directDG_saturatedEdgeMarking_twoOfThree
    (fun e' he' ↦ edgeIsEquivalence_of_edge_eq
      ((SSet.Edge.mk' e').map directDGCoherentNerveToLocalizedQCatMap.hom)
      (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋1⦌) e'))
      rfl he') x e

/-- Unconditional: `overSliceRightRoofToLeftPullback` at the saturated direct-DG marking
reflects markings. -/
theorem directDG_saturated_overSliceRightRoofToLeftPullback_reflectsMarking
    (x : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌)
    (e : (overSliceRightRoof directDGHomotopyCoherentNerveQCat
      (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x) _⦋1⦌) :
    (overSliceRightRoofPullbackMarking directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).marked
      ((overSliceRightRoofToLeftPullback directDGCoherentNerveToLocalizedQCatMap
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
        (fun e' he' ↦ edgeIsEquivalence_of_edge_eq
          ((SSet.Edge.mk' e').map directDGCoherentNerveToLocalizedQCatMap.hom)
          (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋1⦌) e'))
          rfl he') x).app
          (op ⦋1⦌) e) ↔
      (overSliceRightRoofMarking directDGHomotopyCoherentNerveQCat
        (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap) x).marked e :=
  overSliceRightRoofToLeftPullback_reflectsMarking_of_twoOfThree
    directDGCoherentNerveToLocalizedQCatMap
    (saturatedEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
    directDG_saturatedEdgeMarking_twoOfThree
    (fun e' he' ↦ edgeIsEquivalence_of_edge_eq
      ((SSet.Edge.mk' e').map directDGCoherentNerveToLocalizedQCatMap.hom)
      (SSet.Edge.mk' (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋1⦌) e'))
      rfl he') x e

end DirectDGSaturatedMarkingProperties

end UnderSliceLeftRoofClosure
end Infinity
end LeanLCAExactChallenge
