import LeanLCAExactChallenge.Infinity.QCatArrowFibrationPullback
import LeanLCAExactChallenge.Infinity.MetrizableDGCornerLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGRightRoofBaseChange

/-!
# Corner & Iterated-Arrow First-Stage Localization from Vertical Arrow Localization

This module establishes three foundational reductions toward discharging the remaining
first-stage localization obligations (`hPbFirst`, `hPoFirst`, `hIterFirst`) for the direct-DG
model `directDGHomotopyCoherentNerveQCat ⟶ directDGEquivalenceForcingQCat`:

1. **Unconditional inner-horn pullback stability (`hhorn`)**:
   Using `qcatArrowCod_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence` and
   `qcatArrowDom_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence` from
   `QCatArrowFibrationPullback`, we discharge the simplex inner-horn pullback stability
   hypothesis `hhorn` **unconditionally** for `internalHomPrecomp (δ 0) L.obj` and
   `internalHomPrecomp (δ 1) L.obj` for **any** quasicategory `L : SSet.QCat.{u}`.
   This immediately removes `hhorn` from the direct-DG `PullbackCornerShape`,
   `PushoutCornerShape`, and `SquareShape` localization theorems.

2. **Corner first-stage localization (`hPbFirst` & `hPoFirst`) from vertical arrow localization**:
   Combining `cornerFirstMapPullbackIso`, `functorRestriction_pullback_mappingLocalization_of_simplex_horn`,
   the unconditional `hhorn` from Section 1, and a general simplicial 2-simplex factorization
   for strictly vertical markings (`verticalTargetEdgeMarking` / `verticalSourceEdgeMarking`), we
   prove:
   - `MappingQuasicategoryLocalizationProperty` of `pushoutBaseChangeFirstMap hpo ell` at the
     pulled-back corner vertical marking directly from vertical arrow localization `hVert`
     (with zero additional hypotheses);
   - reduction of `hPbFirst` (`PullbackCornerShape.{1}`) to `hVertTarget` + corner base-change
     marking reflection;
   - reduction of `hPoFirst` (`PushoutCornerShape.{1}`) to `hVertSource` + corner base-change
     marking reflection.

3. **Iterated-arrow first-stage localization (`hIterFirst`)**:
   - Strict currying/swap isomorphism identifying `arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)`
     with `functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)` for any `K : SSet.{u}`
     and `v : Δ[0] ⟶ Δ[1]`;
   - Direct vertical-localization reduction of `hIterFirst` via
     `isWLocalizationEquivalence_arrowVertexBaseChangeFirstMap_of_verticalLocalization`;
   - Unconditional `hhorn`-free `SquareShape` localization from arrow localization + `hIterFirst`.
-/

noncomputable section

namespace LeanLCAExactChallenge
namespace Infinity
namespace CornerFirstStageLocalization

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory Simplicial MonoidalCategory
open MetrizableBoundedComplexes

universe u

private lemma edgeIsEquivalence_of_edge_eq_local
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e₁ : SSet.Edge x y} {e₂ : SSet.Edge x' y'}
    (h : EdgeIsEquivalence e₁) (heq : e₁.edge = e₂.edge) :
    EdgeIsEquivalence e₂ := by
  have hx : x = x' := by
    rw [← e₁.src_eq, ← e₂.src_eq, heq]
  have hy : y = y' := by
    rw [← e₁.tgt_eq, ← e₂.tgt_eq, heq]
  subst hx; subst hy
  have hEdge : e₁ = e₂ := by
    cases e₁; cases e₂; cases heq; rfl
  rwa [← hEdge]

private lemma internalHomPrecomp_comp_local
    {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (Q : SSet.{u}) :
    internalHomPrecomp g Q ≫ internalHomPrecomp f Q = internalHomPrecomp (f ≫ g) Q := by
  apply MonoidalClosed.uncurry_injective
  dsimp only [internalHomPrecomp]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    MonoidalClosed.uncurry_pre, ← Category.assoc, MonoidalCategory.whisker_exchange,
    Category.assoc]
  have h : B ◁ (MonoidalClosed.pre g).app Q ≫ (ihom.ev B).app Q =
      g ▷ ((ihom C).obj Q) ≫ (ihom.ev C).app Q := by
    simp
  rw [h, ← Category.assoc, MonoidalCategory.comp_whiskerRight]

private lemma internalHomPrecomp_id_local (A Q : SSet.{u}) :
    internalHomPrecomp (𝟙 A) Q = 𝟙 ((ihom A).obj Q) := by
  dsimp only [internalHomPrecomp]
  simp

/-! ## Section 1: Unconditional Inner-Horn Pullback Stability (`hhorn`) for `δ 0` and `δ 1` -/

section UnconditionalSimplexHornPullback

/-- The canonical strict isomorphism `𝟙_ SSet.{u} ≅ Δ[0]`. -/
def unitIsoDeltaZero : (𝟙_ SSet.{u}) ≅ (Δ[0] : SSet.{u}) where
  hom := SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})
  inv := CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{u})
  hom_inv_id := CartesianMonoidalCategory.toUnit_unique _ _
  inv_hom_id := by
    apply SSet.stdSimplex.isTerminalObj₀.hom_ext

private lemma standardIntervalZero_eq_unitIso_delta1 :
    EnrichedMappingCylinder.standardIntervalZero.{u} =
      unitIsoDeltaZero.{u}.hom ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
  apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

private lemma standardIntervalOne_eq_unitIso_delta0 :
    EnrichedMappingCylinder.standardIntervalOne.{u} =
      unitIsoDeltaZero.{u}.hom ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
  apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  rfl

/-- Strict isomorphism `(ihom Δ[0]).obj L.obj ≅ L.obj` combining `unitIsoDeltaZero` and
`functorQCatUnitIso L`. -/
def ihomDeltaZeroUnitIso (L : SSet.QCat.{u}) :
    ((ihom (Δ[0] : SSet.{u})).obj L.obj) ≅ L.obj where
  hom := internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫
    ((functorQCatUnitIso L).hom.hom : ((ihom (𝟙_ SSet.{u})).obj L.obj) ⟶ L.obj)
  inv := ((functorQCatUnitIso L).inv.hom : L.obj ⟶ ((ihom (𝟙_ SSet.{u})).obj L.obj)) ≫
    internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj
  hom_inv_id := by
    let uHom : ((ihom (𝟙_ SSet.{u})).obj L.obj) ⟶ L.obj := (functorQCatUnitIso L).hom.hom
    let uInv : L.obj ⟶ ((ihom (𝟙_ SSet.{u})).obj L.obj) := (functorQCatUnitIso L).inv.hom
    have hhi : uHom ≫ uInv = 𝟙 ((ihom (𝟙_ SSet.{u})).obj L.obj) :=
      congrArg (fun f ↦ f.hom) (functorQCatUnitIso L).hom_inv_id
    change (internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫ uHom) ≫
        (uInv ≫ internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj) = 𝟙 _
    calc
      (internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫ uHom) ≫
          (uInv ≫ internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj)
          = internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫
              (uHom ≫ uInv) ≫ internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj := by
            simp only [Category.assoc]
      _ = internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫
            internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj := by
            rw [hhi, Category.id_comp]
      _ = internalHomPrecomp (unitIsoDeltaZero.{u}.inv ≫ unitIsoDeltaZero.{u}.hom) L.obj :=
            internalHomPrecomp_comp_local _ _ _
      _ = 𝟙 _ := by
            rw [unitIsoDeltaZero.inv_hom_id, internalHomPrecomp_id_local]
  inv_hom_id := by
    let uHom : ((ihom (𝟙_ SSet.{u})).obj L.obj) ⟶ L.obj := (functorQCatUnitIso L).hom.hom
    let uInv : L.obj ⟶ ((ihom (𝟙_ SSet.{u})).obj L.obj) := (functorQCatUnitIso L).inv.hom
    have hpre : internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj ≫
        internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj =
        𝟙 ((ihom (𝟙_ SSet.{u})).obj L.obj) := by
      rw [internalHomPrecomp_comp_local, unitIsoDeltaZero.hom_inv_id, internalHomPrecomp_id_local]
    change (uInv ≫ internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj) ≫
        (internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫ uHom) = 𝟙 L.obj
    calc
      (uInv ≫ internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj) ≫
          (internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫ uHom)
          = uInv ≫
              (internalHomPrecomp unitIsoDeltaZero.{u}.inv L.obj ≫
                internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj) ≫ uHom := by
            simp only [Category.assoc]
      _ = uInv ≫ uHom := by
            rw [hpre, Category.id_comp]
      _ = 𝟙 L.obj := congrArg (fun f ↦ f.hom) (functorQCatUnitIso L).inv_hom_id

/-- Strict identification `internalHomPrecomp (δ 0) L.obj ≫ (ihomDeltaZeroUnitIso L).hom = (qcatArrowCod L).hom`. -/
theorem internalHomPrecomp_delta0_comp_unitIso (L : SSet.QCat.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj ≫ (ihomDeltaZeroUnitIso L).hom =
      (qcatArrowCod L).hom := by
  have hpre : internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj ≫
      internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj =
      internalHomPrecomp EnrichedMappingCylinder.standardIntervalOne.{u} L.obj := by
    rw [standardIntervalOne_eq_unitIso_delta0]
    exact internalHomPrecomp_comp_local _ _ _
  let uHom : ((ihom (𝟙_ SSet.{u})).obj L.obj) ⟶ L.obj := (functorQCatUnitIso L).hom.hom
  change internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj ≫
      (internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫ uHom) =
      internalHomPrecomp EnrichedMappingCylinder.standardIntervalOne.{u} L.obj ≫ uHom
  rw [← Category.assoc, hpre]

/-- Strict identification `internalHomPrecomp (δ 1) L.obj ≫ (ihomDeltaZeroUnitIso L).hom = (qcatArrowDom L).hom`. -/
theorem internalHomPrecomp_delta1_comp_unitIso (L : SSet.QCat.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj ≫ (ihomDeltaZeroUnitIso L).hom =
      (qcatArrowDom L).hom := by
  have hpre : internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj ≫
      internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj =
      internalHomPrecomp EnrichedMappingCylinder.standardIntervalZero.{u} L.obj := by
    rw [standardIntervalZero_eq_unitIso_delta1]
    exact internalHomPrecomp_comp_local _ _ _
  let uHom : ((ihom (𝟙_ SSet.{u})).obj L.obj) ⟶ L.obj := (functorQCatUnitIso L).hom.hom
  change internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj ≫
      (internalHomPrecomp unitIsoDeltaZero.{u}.hom L.obj ≫ uHom) =
      internalHomPrecomp EnrichedMappingCylinder.standardIntervalZero.{u} L.obj ≫ uHom
  rw [← Category.assoc, hpre]

/-- General transfer of `IsBicategoricalEquivalence` on `internalHomPrecomp` from
`pullback.map (i ≫ σ') p' σ' p' i (𝟙 _) (𝟙 _)` to `pullback.snd i (pullback.fst g p)`
when `p ≫ e.hom = p'` and `g ≫ e.hom = σ'` for a strict isomorphism `e : Y ≅ Y'`. -/
private theorem pullback_snd_internalHomPrecomp_isBicategoricalEquivalence_of_iso
    {A B Y Y' Z : SSet.{u}} (i : A ⟶ B) (g : B ⟶ Y) (p : Z ⟶ Y) (p' : Z ⟶ Y')
    (e : Y ≅ Y') (hp : p ≫ e.hom = p') (Q : SSet.QCat.{u})
    (hEquiv : IsBicategoricalEquivalence
      (functorQCatRestriction
        (pullback.map (i ≫ (g ≫ e.hom)) p' (g ≫ e.hom) p' i (𝟙 Z) (𝟙 Y')
          (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q)) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp (pullback.snd i (pullback.fst g p)) Q.obj) :
        internalHomQCat (pullback g p) Q.obj inferInstance ⟶
          internalHomQCat (pullback i (pullback.fst g p)) Q.obj inferInstance) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  let eFull : pullback g p ≅ pullback (g ≫ e.hom) p' :=
    { hom := pullback.lift (pullback.fst g p) (pullback.snd g p) (by
        rw [← hp, ← Category.assoc, ← Category.assoc, pullback.condition])
      inv := pullback.lift (pullback.fst (g ≫ e.hom) p') (pullback.snd (g ≫ e.hom) p') (by
        apply (cancel_mono e.hom).1
        rw [Category.assoc, Category.assoc, hp]
        exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp }
  let eHorn : pullback i (pullback.fst g p) ≅ pullback (i ≫ (g ≫ e.hom)) p' :=
    { hom := pullback.lift
        (pullback.fst i (pullback.fst g p))
        (pullback.snd i (pullback.fst g p) ≫ pullback.snd g p)
        (by
          calc
            pullback.fst i (pullback.fst g p) ≫ i ≫ g ≫ e.hom
                = ((pullback.fst i (pullback.fst g p) ≫ i) ≫ g) ≫ e.hom := by
                  simp only [Category.assoc]
            _ = ((pullback.snd i (pullback.fst g p) ≫ pullback.fst g p) ≫ g) ≫ e.hom := by
                  rw [pullback.condition]
            _ = (pullback.snd i (pullback.fst g p) ≫ pullback.fst g p ≫ g) ≫ e.hom := by
                  simp only [Category.assoc]
            _ = (pullback.snd i (pullback.fst g p) ≫ pullback.snd g p ≫ p) ≫ e.hom := by
                  rw [pullback.condition]
            _ = (pullback.snd i (pullback.fst g p) ≫ pullback.snd g p) ≫ p' := by
                  rw [← hp]; simp only [Category.assoc])
      inv := pullback.lift
        (pullback.fst (i ≫ (g ≫ e.hom)) p')
        (pullback.lift (pullback.fst (i ≫ (g ≫ e.hom)) p' ≫ i)
          (pullback.snd (i ≫ (g ≫ e.hom)) p') (by
            apply (cancel_mono e.hom).1
            calc
              (pullback.fst (i ≫ g ≫ e.hom) p' ≫ i) ≫ g ≫ e.hom
                  = pullback.fst (i ≫ g ≫ e.hom) p' ≫ i ≫ g ≫ e.hom := by
                    simp only [Category.assoc]
              _ = pullback.snd (i ≫ g ≫ e.hom) p' ≫ p' := pullback.condition
              _ = pullback.snd (i ≫ g ≫ e.hom) p' ≫ p ≫ e.hom := by rw [hp]
              _ = (pullback.snd (i ≫ g ≫ e.hom) p' ≫ p) ≫ e.hom := by
                    simp only [Category.assoc]))
        (by rw [pullback.lift_fst])
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · rw [Category.assoc, pullback.lift_snd]
          apply pullback.hom_ext
          · simp [pullback.condition]
          · simp
      inv_hom_id := by
        apply pullback.hom_ext <;> simp }
  have hcomm :
      pullback.snd i (pullback.fst g p) ≫ eFull.hom =
        eHorn.hom ≫
          pullback.map (i ≫ (g ≫ e.hom)) p' (g ≫ e.hom) p' i (𝟙 Z) (𝟙 Y')
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]) := by
    apply pullback.hom_ext
    · dsimp only [eFull, eHorn, pullback.map]
      rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        ← Category.assoc, pullback.lift_fst]
      exact pullback.condition.symm
    · dsimp only [eFull, eHorn, pullback.map]
      rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
        Category.comp_id, pullback.lift_snd]
  let fBase :
      internalHomQCat (pullback (g ≫ e.hom) p') Q.obj inferInstance ⟶
        internalHomQCat (pullback (i ≫ (g ≫ e.hom)) p') Q.obj inferInstance :=
    functorQCatRestriction
      (pullback.map (i ≫ (g ≫ e.hom)) p' (g ≫ e.hom) p' i (𝟙 Z) (𝟙 Y')
        (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q
  let isoFull :
      internalHomQCat (pullback g p) Q.obj inferInstance ≅
        internalHomQCat (pullback (g ≫ e.hom) p') Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp eFull.inv Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp eFull.hom Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eFull.inv Q.obj ≫ internalHomPrecomp eFull.hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp_local, eFull.hom_inv_id, internalHomPrecomp_id_local]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eFull.hom Q.obj ≫ internalHomPrecomp eFull.inv Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp_local, eFull.inv_hom_id, internalHomPrecomp_id_local] }
  let isoHorn :
      internalHomQCat (pullback (i ≫ (g ≫ e.hom)) p') Q.obj inferInstance ≅
        internalHomQCat (pullback i (pullback.fst g p)) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp eHorn.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp eHorn.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eHorn.hom Q.obj ≫ internalHomPrecomp eHorn.inv Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp_local, eHorn.inv_hom_id, internalHomPrecomp_id_local]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eHorn.inv Q.obj ≫ internalHomPrecomp eHorn.hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp_local, eHorn.hom_inv_id, internalHomPrecomp_id_local] }
  have hfac :
      (ObjectProperty.homMk
        (internalHomPrecomp (pullback.snd i (pullback.fst g p)) Q.obj) :
        internalHomQCat (pullback g p) Q.obj inferInstance ⟶
          internalHomQCat (pullback i (pullback.fst g p)) Q.obj inferInstance) =
        isoFull.hom ≫ fBase ≫ isoHorn.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp (pullback.snd i (pullback.fst g p)) Q.obj =
      internalHomPrecomp eFull.inv Q.obj ≫
        internalHomPrecomp
          (pullback.map (i ≫ (g ≫ e.hom)) p' (g ≫ e.hom) p' i (𝟙 Z) (𝟙 Y')
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q.obj ≫
          internalHomPrecomp eHorn.hom Q.obj
    rw [internalHomPrecomp_comp_local, internalHomPrecomp_comp_local, ← hcomm,
      Category.assoc, eFull.hom_inv_id, Category.comp_id]
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk
      (internalHomPrecomp (pullback.snd i (pullback.fst g p)) Q.obj) :
      internalHomQCat (pullback g p) Q.obj inferInstance ⟶
        internalHomQCat (pullback i (pullback.fst g p)) Q.obj inferInstance)
  rw [hfac]
  exact
    IsBicategoricalEquivalence.comp
      (isBicategoricalEquivalence_of_strictIso isoFull)
      (IsBicategoricalEquivalence.comp hEquiv (isBicategoricalEquivalence_of_strictIso isoHorn))

/-- **Unconditional inner-horn pullback stability for `internalHomPrecomp (δ 0) L.obj`**:
discharges `hhorn` for target evaluation `ev₁ : Fun(Δ[1], L) ⟶ Fun(Δ[0], L)` on ANY
quasicategory `L : SSet.QCat.{u}`. -/
theorem cornerFirstStage_internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (Q : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 1))
    (hk0 : 0 < k) (hkn : k < Fin.last n)
    (g : (Δ[n] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn n k).ι
            (pullback.fst g (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj))) Q.obj) :
        internalHomQCat
          (pullback g (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj))
          Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn n k).ι
              (pullback.fst g (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj)))
            Q.obj inferInstance) := by
  have hk0' : 0 < k.val := hk0
  have hkn' : k.val < n := hkn
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      exact pullback_snd_internalHomPrecomp_isBicategoricalEquivalence_of_iso
        (SSet.horn (r + 2) k).ι g
        (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) L.obj)
        (qcatArrowCod L).hom (ihomDeltaZeroUnitIso L)
        (internalHomPrecomp_delta0_comp_unitIso L) Q
        (qcatArrowCod_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
          L r k hk0' hkn' (g ≫ (ihomDeltaZeroUnitIso L).hom) Q)

/-- **Unconditional inner-horn pullback stability for `internalHomPrecomp (δ 1) L.obj`**:
discharges `hhorn` for source evaluation `ev₀ : Fun(Δ[1], L) ⟶ Fun(Δ[0], L)` on ANY
quasicategory `L : SSet.QCat.{u}`. -/
theorem cornerFirstStage_internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
    (L : SSet.QCat.{u}) (Q : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 1))
    (hk0 : 0 < k) (hkn : k < Fin.last n)
    (g : (Δ[n] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn n k).ι
            (pullback.fst g (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj))) Q.obj) :
        internalHomQCat
          (pullback g (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj))
          Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn n k).ι
              (pullback.fst g (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj)))
            Q.obj inferInstance) := by
  have hk0' : 0 < k.val := hk0
  have hkn' : k.val < n := hkn
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      exact pullback_snd_internalHomPrecomp_isBicategoricalEquivalence_of_iso
        (SSet.horn (r + 2) k).ι g
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) L.obj)
        (qcatArrowDom L).hom (ihomDeltaZeroUnitIso L)
        (internalHomPrecomp_delta1_comp_unitIso L) Q
        (qcatArrowDom_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
          L r k hk0' hkn' (g ≫ (ihomDeltaZeroUnitIso L).hom) Q)

/-- **`hhorn`-free direct-DG `PullbackCornerShape` localization** from arrow localization
and `hPbFirst`. -/
theorem directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap_noHorn
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap hArrow hPbFirst
    (cornerFirstStage_internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
      directDGEquivalenceForcingQCat)

/-- **`hhorn`-free direct-DG `PushoutCornerShape` localization** from arrow localization
and `hPoFirst`. -/
theorem directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap_noHorn
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap hArrow hPoFirst
    (cornerFirstStage_internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
      directDGEquivalenceForcingQCat)

end UnconditionalSimplexHornPullback

/-! ## Section 2: Corner First-Stage Localization (`hPbFirst` & `hPoFirst`) from Vertical Arrow Localization -/

section CornerFirstStageFromVertical

/-- Generalized two-stage submarking localization theorem: replaces the literal inclusion
`W₀ ≤ W₁` in `isWLocalizationEquivalence_of_submarking_localization_and_reflection` with the
weaker condition that every functor inverting `W₁` also inverts `W₀`. -/
theorem isWLocalizationEquivalence_of_inverts_submarking_localization_and_reflection
    {A B : SSet.QCat.{u}}
    {W₀ W₁ : EdgeMarking A.obj} {WB : EdgeMarking B.obj}
    (hSub : ∀ (Q : SSet.QCat.{u}) (F : A.obj ⟶ Q.obj),
      InvertsMarkedEdges W₁ F → InvertsMarkedEdges W₀ F)
    (u : A ⟶ B)
    (hPres : ∀ e : A.obj _⦋1⦌, W₁.marked e → WB.marked (u.hom.app (op ⦋1⦌) e))
    (hLoc : MappingQuasicategoryLocalizationProperty W₀ u)
    (hReflect : ∀ (Q : SSet.QCat.{u}) (F : B.obj ⟶ Q.obj),
      InvertsMarkedEdges W₁ (u.hom ≫ F) → InvertsMarkedEdges WB F) :
    IsWLocalizationEquivalence W₁ WB u.hom hPres := by
  intro Q
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory ((ihom A.obj).obj Q.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom B.obj).obj Q.obj) := quasicategory_ihom
  obtain ⟨hLocAt⟩ := hLoc.universal Q
  let X₀ : SSet.QCat.{u} :=
    internalHomQCat B.obj Q.obj (@quasicategory_ihom B.obj Q.obj Q.property)
  let Y₀ : SSet.QCat.{u} :=
    relativeInternalHomQCat W₀ Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W₀)
  let f : X₀ ⟶ Y₀ :=
    ObjectProperty.homMk (internalHomPrecompToRelative W₀ u.hom Q.obj hLoc.inverts)
  have hf_eq : IsBicategoricalEquivalence f := by
    have hcomp : hLocAt.comparison =
        internalHomPrecompToRelative W₀ u.hom Q.obj hLoc.inverts := by
      apply (cancel_mono (relativeInternalHom W₀ Q.obj).ι).1
      rw [hLocAt.comparison_comp_inclusion, internalHomPrecompToRelative_comp_inclusion]
    have hEq' :
        (ObjectProperty.homMk hLocAt.comparison :
          internalHomQCat B.obj Q.obj hLocAt.sourceQuasicategory ⟶
            relativeInternalHomQCat W₀ Q.obj hLocAt.targetQuasicategory) = f := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hcomp
    rw [← hEq']
    exact hLocAt.isEquivalence
  let P : Y₀.obj _⦋0⦌ → Prop :=
    fun y ↦ InvertsMarkedEdges W₁ (internalHomVertexMap A.obj Q.obj y.1)
  have hP : IsRepleteVertexPredicate P := by
    intro y₁ y₂ e he
    have he' : EdgeIsEquivalence (e.map (relativeInternalHom W₀ Q.obj).ι) := he.map _
    exact invertsMarkedEdges_isReplete W₁ Q (e.map (relativeInternalHom W₀ Q.obj).ι) he'
  let PX : X₀.obj _⦋0⦌ → Prop := fun x ↦ P (f.hom.app (op ⦋0⦌) x)
  have hPX_iff : ∀ x : X₀.obj _⦋0⦌,
      PX x ↔ InvertsMarkedEdges WB (internalHomVertexMap B.obj Q.obj x) := by
    intro x
    have hmap : internalHomVertexMap A.obj Q.obj (f.hom.app (op ⦋0⦌) x).1 =
        u.hom ≫ internalHomVertexMap B.obj Q.obj x := by
      have h1 : (f.hom.app (op ⦋0⦌) x).1 =
          (internalHomPrecomp u.hom Q.obj).app (op ⦋0⦌) x := by
        have hcomp : f.hom ≫ (relativeInternalHom W₀ Q.obj).ι = internalHomPrecomp u.hom Q.obj :=
          internalHomPrecompToRelative_comp_inclusion W₀ u.hom Q.obj hLoc.inverts
        have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌)) x
        exact happ
      rw [h1]
      exact internalHomVertexMap_precomp u.hom x
    constructor
    · intro hx
      exact hReflect Q (internalHomVertexMap B.obj Q.obj x) (hmap ▸ hx)
    · intro hx e he
      rw [hmap]
      exact edgeIsEquivalence_of_edge_eq_local (hx (u.hom.app (op ⦋1⦌) e) (hPres e he))
        (by simp [SSet.Edge.map_edge, SSet.Edge.mk'_edge])
  have hf_range : SSet.Subcomplex.range ((fullSubcomplexOnVertices X₀.obj PX).ι ≫ f.hom) ≤
      fullSubcomplexOnVertices Y₀.obj P := by
    rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
    change P (Y₀.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op (f.hom.app U s))
    rw [← NatTrans.naturality_apply]
    exact hs i
  let f'Hom : (fullSubcomplexOnVertices X₀.obj PX).toSSet ⟶
      (fullSubcomplexOnVertices Y₀.obj P).toSSet :=
    SSet.Subcomplex.lift ((fullSubcomplexOnVertices X₀.obj PX).ι ≫ f.hom) hf_range
  let f' : fullSubcomplexOnVerticesQCat X₀ PX ⟶ fullSubcomplexOnVerticesQCat Y₀ P :=
    ObjectProperty.homMk f'Hom
  have hf'_eq : IsBicategoricalEquivalence f' :=
    fullSubcomplexOnVertices_isBicategoricalEquivalence_of_replete f hf_eq P hP
  let eXHom : (relativeInternalHom WB Q.obj).toSSet ⟶ (fullSubcomplexOnVertices X₀.obj PX).toSSet :=
    SSet.Subcomplex.lift
      ((relativeInternalHom WB Q.obj).ι : (relativeInternalHom WB Q.obj).toSSet ⟶ X₀.obj)
      (by
        rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
        exact (hPX_iff _).2 (hs i))
  let eXInv : (fullSubcomplexOnVertices X₀.obj PX).toSSet ⟶ (relativeInternalHom WB Q.obj).toSSet :=
    SSet.Subcomplex.lift
      ((fullSubcomplexOnVertices X₀.obj PX).ι :
        (fullSubcomplexOnVertices X₀.obj PX).toSSet ⟶ (ihom B.obj).obj Q.obj)
      (by
        rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
        exact (hPX_iff _).1 (hs i))
  let eX :
      relativeInternalHomQCat WB Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory B.obj Q.obj Q.property WB) ≅
        fullSubcomplexOnVerticesQCat X₀ PX :=
    { hom := ObjectProperty.homMk eXHom
      inv := ObjectProperty.homMk eXInv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
        change (eXHom ≫ eXInv) ≫ (relativeInternalHom WB Q.obj).ι =
          𝟙 _ ≫ (relativeInternalHom WB Q.obj).ι
        rw [Category.assoc]
        have h1 : eXInv ≫ (relativeInternalHom WB Q.obj).ι =
            ((fullSubcomplexOnVertices X₀.obj PX).ι :
              (fullSubcomplexOnVertices X₀.obj PX).toSSet ⟶ (ihom B.obj).obj Q.obj) :=
          SSet.Subcomplex.lift_ι
            ((fullSubcomplexOnVertices X₀.obj PX).ι :
              (fullSubcomplexOnVertices X₀.obj PX).toSSet ⟶ (ihom B.obj).obj Q.obj) _
        have h2 : eXHom ≫ ((fullSubcomplexOnVertices X₀.obj PX).ι :
            (fullSubcomplexOnVertices X₀.obj PX).toSSet ⟶ (ihom B.obj).obj Q.obj) =
            (relativeInternalHom WB Q.obj).ι :=
          SSet.Subcomplex.lift_ι _ _
        rw [h1]
        exact h2.trans (Category.id_comp _).symm
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (fullSubcomplexOnVertices X₀.obj PX).ι).1
        change (eXInv ≫ eXHom) ≫ (fullSubcomplexOnVertices X₀.obj PX).ι =
          𝟙 _ ≫ (fullSubcomplexOnVertices X₀.obj PX).ι
        rw [Category.assoc]
        have h1 : eXHom ≫ (fullSubcomplexOnVertices X₀.obj PX).ι =
            ((relativeInternalHom WB Q.obj).ι : (relativeInternalHom WB Q.obj).toSSet ⟶ X₀.obj) :=
          SSet.Subcomplex.lift_ι _ _
        have h2 : eXInv ≫ ((relativeInternalHom WB Q.obj).ι :
            (relativeInternalHom WB Q.obj).toSSet ⟶ X₀.obj) =
            (fullSubcomplexOnVertices X₀.obj PX).ι :=
          SSet.Subcomplex.lift_ι _ _
        rw [h1]
        exact h2.trans (Category.id_comp _).symm }
  let ιY₀ : Y₀.obj ⟶ ((ihom A.obj).obj Q.obj) := (relativeInternalHom W₀ Q.obj).ι
  let eYHom : (fullSubcomplexOnVertices Y₀.obj P).toSSet ⟶ (relativeInternalHom W₁ Q.obj).toSSet :=
    SSet.Subcomplex.lift ((fullSubcomplexOnVertices Y₀.obj P).ι ≫ ιY₀) (by
      rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
      exact hs i)
  let liftW₁ToW₀ : (relativeInternalHom W₁ Q.obj).toSSet ⟶ Y₀.obj :=
    SSet.Subcomplex.lift (relativeInternalHom W₁ Q.obj).ι (by
      rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
      exact hSub Q _ (hs i))
  let eYInv : (relativeInternalHom W₁ Q.obj).toSSet ⟶ (fullSubcomplexOnVertices Y₀.obj P).toSSet :=
    SSet.Subcomplex.lift liftW₁ToW₀ (by
      rintro U _ ⟨⟨s, hs⟩, rfl⟩ i
      exact hs i)
  let eY :
      fullSubcomplexOnVerticesQCat Y₀ P ≅
        relativeInternalHomQCat W₁ Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory A.obj Q.obj Q.property W₁) :=
    { hom := ObjectProperty.homMk eYHom
      inv := ObjectProperty.homMk eYInv
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (fullSubcomplexOnVertices Y₀.obj P).ι).1
        apply (cancel_mono (relativeInternalHom W₀ Q.obj).ι).1
        change ((eYHom ≫ eYInv) ≫ (fullSubcomplexOnVertices Y₀.obj P).ι) ≫ ιY₀ =
          (𝟙 _ ≫ (fullSubcomplexOnVertices Y₀.obj P).ι) ≫ ιY₀
        have h1 : eYInv ≫ (fullSubcomplexOnVertices Y₀.obj P).ι = liftW₁ToW₀ :=
          SSet.Subcomplex.lift_ι _ _
        have h2 : liftW₁ToW₀ ≫ ιY₀ = (relativeInternalHom W₁ Q.obj).ι :=
          SSet.Subcomplex.lift_ι _ _
        have h3 : eYHom ≫ (relativeInternalHom W₁ Q.obj).ι =
            (fullSubcomplexOnVertices Y₀.obj P).ι ≫ ιY₀ :=
          SSet.Subcomplex.lift_ι _ _
        rw [Category.assoc, Category.assoc, ← Category.assoc eYInv, h1, h2, h3, Category.id_comp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
        change (eYInv ≫ eYHom) ≫ (relativeInternalHom W₁ Q.obj).ι =
          𝟙 _ ≫ (relativeInternalHom W₁ Q.obj).ι
        have h1 : eYHom ≫ (relativeInternalHom W₁ Q.obj).ι =
            (fullSubcomplexOnVertices Y₀.obj P).ι ≫ ιY₀ :=
          SSet.Subcomplex.lift_ι _ _
        have h2 : eYInv ≫ (fullSubcomplexOnVertices Y₀.obj P).ι = liftW₁ToW₀ :=
          SSet.Subcomplex.lift_ι _ _
        have h3 : liftW₁ToW₀ ≫ ιY₀ = (relativeInternalHom W₁ Q.obj).ι :=
          SSet.Subcomplex.lift_ι _ _
        rw [Category.assoc, h1, ← Category.assoc, h2, h3, Category.id_comp] }
  have hFac :
      eX.hom ≫ f' ≫ eY.hom = relativeInternalHomPrecompQCatOfMarking u.hom hPres Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    change (eXHom ≫ f'Hom ≫ eYHom) ≫ (relativeInternalHom W₁ Q.obj).ι =
      relativeInternalHomPrecompOfMarking u.hom hPres Q ≫ (relativeInternalHom W₁ Q.obj).ι
    have h1 : eYHom ≫ (relativeInternalHom W₁ Q.obj).ι =
        (fullSubcomplexOnVertices Y₀.obj P).ι ≫ ιY₀ :=
      SSet.Subcomplex.lift_ι _ _
    have h2 : f'Hom ≫ (fullSubcomplexOnVertices Y₀.obj P).ι =
        (fullSubcomplexOnVertices X₀.obj PX).ι ≫ f.hom :=
      SSet.Subcomplex.lift_ι _ _
    have h3 : f.hom ≫ ιY₀ = internalHomPrecomp u.hom Q.obj :=
      internalHomPrecompToRelative_comp_inclusion W₀ u.hom Q.obj hLoc.inverts
    have h4 : eXHom ≫ ((fullSubcomplexOnVertices X₀.obj PX).ι :
        (fullSubcomplexOnVertices X₀.obj PX).toSSet ⟶ (ihom B.obj).obj Q.obj) =
        (relativeInternalHom WB Q.obj).ι :=
      SSet.Subcomplex.lift_ι _ _
    rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, Category.assoc, h1,
      ← Category.assoc f'Hom, h2, Category.assoc, h3]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ internalHomPrecomp u.hom Q.obj) h4)
  rw [← hFac]
  exact IsBicategoricalEquivalence.comp
    (isBicategoricalEquivalence_of_strictIso eX)
    (IsBicategoricalEquivalence.comp hf'_eq (isBicategoricalEquivalence_of_strictIso eY))

private lemma sset_hom_map_apply {X Y : SSet.{u}} (f : X ⟶ Y) {U V : SimplexCategoryᵒᵖ}
    (φ : U ⟶ V) (x : X.obj U) :
    f.app V (X.map φ x) = Y.map φ (f.app U x) :=
  ConcreteCategory.congr_hom (f.naturality φ) x

private lemma sset_hom_delta_apply {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    f.app (op ⦋n⦌) (X.δ i x) = Y.δ i (f.app (op ⦋n + 1⦌) x) :=
  sset_hom_map_apply f (SimplexCategory.δ i).op x

private lemma edgeIsEquivalence_d1_of_d2_d0_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)))
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) := by
  have hd01 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd00 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ) :=
    congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))
  let e2 := SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)
  let e0 := SSet.Edge.mk (Q.δ (0 : Fin 3) σ) hd01 rfl
  let e1 := SSet.Edge.mk (Q.δ (1 : Fin 3) σ) hd11 hd00
  have hcomp : SSet.Edge.CompStruct e2 e0 e1 := ⟨σ, rfl, rfl, rfl⟩
  have h0' : EdgeIsEquivalence e0 :=
    edgeIsEquivalence_of_edge_eq_local h0 rfl
  have h1' : EdgeIsEquivalence e1 := by
    unfold EdgeIsEquivalence at h2 h0' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    rw [← hcomp_eq]
    exact inferInstance
  exact edgeIsEquivalence_of_edge_eq_local h1' rfl

private lemma sset_hom_eq_apply {X Y : SSet.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    f.app U x = g.app U x :=
  congrArg (fun k : X ⟶ Y ↦ k.app U x) h

private lemma sset_iso_hom_inv_apply {X Y : SSet.{u}} (e : X ≅ Y)
    (U : SimplexCategoryᵒᵖ) (x : X.obj U) :
    e.inv.app U (e.hom.app U x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id U) x

private lemma sset_iso_inv_hom_apply {X Y : SSet.{u}} (e : X ≅ Y)
    (U : SimplexCategoryᵒᵖ) (y : Y.obj U) :
    e.hom.app U (e.inv.app U y) = y :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id U) y

/-- The pulled-back corner vertical edge marking on `Fun(K, A)` for a corner pushout
`hpo : IsPushout v v i' g'` and a vertical edge marking `WV` on `Fun(Δ[1], A)`:
an edge `e` in `Fun(K, A)` is marked iff its `g'`-leg lies in `WV` and its `i'`-leg is an
`EdgeIsEquivalence` in `Fun(Δ[1], A)`. -/
def cornerPullbackVerticalEdgeMarking
    {K : SSet.{u}} {i' g' : (Δ[1] : SSet.{u}) ⟶ K}
    {A : SSet.QCat.{u}} (WV : EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj)) :
    EdgeMarking ((ihom K).obj A.obj) where
  marked e :=
    WV.marked ((internalHomPrecomp g' A.obj).app (op ⦋1⦌) e) ∧
      EdgeIsEquivalence (SSet.Edge.mk' ((internalHomPrecomp i' A.obj).app (op ⦋1⦌) e))
  id_marked x := by
    have _ : SSet.Quasicategory A.obj := A.property
    have _ : SSet.Quasicategory ((ihom K).obj A.obj) := quasicategory_ihom
    have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj A.obj) := quasicategory_ihom
    constructor
    · have hnat :
          (internalHomPrecomp g' A.obj).app (op ⦋1⦌)
            (((ihom K).obj A.obj).map (SimplexCategory.σ (0 : Fin 1)).op x) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).map (SimplexCategory.σ (0 : Fin 1)).op
            ((internalHomPrecomp g' A.obj).app (op ⦋0⦌) x) :=
        sset_hom_map_apply (internalHomPrecomp g' A.obj) (SimplexCategory.σ (0 : Fin 1)).op x
      change WV.marked ((internalHomPrecomp g' A.obj).app (op ⦋1⦌)
        (((ihom K).obj A.obj).map (SimplexCategory.σ (0 : Fin 1)).op x))
      rw [hnat]
      exact WV.id_marked _
    · exact edgeIsEquivalence_of_edge_eq_local
        ((edgeIsEquivalence_id x).map (internalHomPrecomp i' A.obj))
        (by rw [SSet.Edge.map_edge, SSet.Edge.id_edge, SSet.Edge.mk'_edge])

/-- Transfer of `MappingQuasicategoryLocalizationProperty` along strict isomorphisms on domain
and codomain. -/
private theorem mappingLocalization_of_strictIso_comm
    {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    {W₁ : EdgeMarking X₁.obj} {W₂ : EdgeMarking X₂.obj}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂)
    (hcomm : f₁ ≫ eY.hom = eX.hom ≫ f₂)
    (hmark : ∀ e : X₁.obj _⦋1⦌, W₁.marked e ↔ W₂.marked (eX.hom.hom.app (op ⦋1⦌) e))
    (hloc₂ : MappingQuasicategoryLocalizationProperty W₂ f₂) :
    MappingQuasicategoryLocalizationProperty W₁ f₁ := by
  have _ : SSet.Quasicategory X₁.obj := X₁.property
  have _ : SSet.Quasicategory Y₁.obj := Y₁.property
  have _ : SSet.Quasicategory X₂.obj := X₂.property
  have _ : SSet.Quasicategory Y₂.obj := Y₂.property
  have hinv₁ : InvertsMarkedEdges W₁ f₁.hom := by
    intro e he
    have h2 : EdgeIsEquivalence ((SSet.Edge.mk' (eX.hom.hom.app (op ⦋1⦌) e)).map f₂.hom) :=
      hloc₂.inverts _ ((hmark e).1 he)
    have h3 : EdgeIsEquivalence
        (((SSet.Edge.mk' (eX.hom.hom.app (op ⦋1⦌) e)).map f₂.hom).map eY.inv.hom) :=
      h2.map eY.inv.hom
    refine edgeIsEquivalence_of_edge_eq_local h3 ?_
    have hf₁_hom : f₁.hom = eX.hom.hom ≫ f₂.hom ≫ eY.inv.hom := by
      have hcomm_hom : f₁.hom ≫ eY.hom.hom = eX.hom.hom ≫ f₂.hom := congrArg (·.hom) hcomm
      have heY : eY.hom.hom ≫ eY.inv.hom = 𝟙 Y₁.obj := congrArg (·.hom) eY.hom_inv_id
      calc f₁.hom = f₁.hom ≫ 𝟙 Y₁.obj := (Category.comp_id _).symm
        _ = f₁.hom ≫ eY.hom.hom ≫ eY.inv.hom := by rw [← heY]
        _ = (f₁.hom ≫ eY.hom.hom) ≫ eY.inv.hom := (Category.assoc _ _ _).symm
        _ = (eX.hom.hom ≫ f₂.hom) ≫ eY.inv.hom := by rw [hcomm_hom]
        _ = eX.hom.hom ≫ f₂.hom ≫ eY.inv.hom := Category.assoc _ _ _
    rw [hf₁_hom]
    simp [SSet.Edge.map_edge, SSet.Edge.mk'_edge]
  refine ⟨hinv₁, fun Q ↦ ?_⟩
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory ((ihom Y₁.obj).obj Q.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom Y₂.obj).obj Q.obj) := quasicategory_ihom
  obtain ⟨hAt₂⟩ := hloc₂.universal Q
  let eDomQ :
      internalHomQCat Y₁.obj Q.obj inferInstance ≅
        internalHomQCat Y₂.obj Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp eY.inv.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp eY.hom.hom Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eY.inv.hom Q.obj ≫ internalHomPrecomp eY.hom.hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp_local,
          show eY.hom.hom ≫ eY.inv.hom = 𝟙 Y₁.obj from congrArg (·.hom) eY.hom_inv_id,
          internalHomPrecomp_id_local]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change internalHomPrecomp eY.hom.hom Q.obj ≫ internalHomPrecomp eY.inv.hom Q.obj = 𝟙 _
        rw [internalHomPrecomp_comp_local,
          show eY.inv.hom ≫ eY.hom.hom = 𝟙 Y₂.obj from congrArg (·.hom) eY.inv_hom_id,
          internalHomPrecomp_id_local] }
  have hpresX : ∀ e : X₁.obj _⦋1⦌, W₁.marked e → W₂.marked (eX.hom.hom.app (op ⦋1⦌) e) :=
    fun e he ↦ (hmark e).1 he
  have hpresXinv : ∀ e : X₂.obj _⦋1⦌, W₂.marked e → W₁.marked (eX.inv.hom.app (op ⦋1⦌) e) := by
    intro e he
    rw [hmark]
    have hcancel : eX.hom.hom.app (op ⦋1⦌) (eX.inv.hom.app (op ⦋1⦌) e) = e :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (·.hom) eX.inv_hom_id) (op ⦋1⦌)) e
    rw [hcancel]
    exact he
  let eCodQ :
      relativeInternalHomQCat W₂ Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory X₂.obj Q.obj Q.property W₂) ≅
        relativeInternalHomQCat W₁ Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory X₁.obj Q.obj Q.property W₁) :=
    { hom := relativeInternalHomPrecompQCatOfMarking eX.hom.hom hpresX Q
      inv := relativeInternalHomPrecompQCatOfMarking eX.inv.hom hpresXinv Q
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom W₂ Q.obj).ι).1
        change (relativeInternalHomPrecompOfMarking eX.hom.hom hpresX Q ≫
          relativeInternalHomPrecompOfMarking eX.inv.hom hpresXinv Q) ≫
            (relativeInternalHom W₂ Q.obj).ι = 𝟙 _ ≫ (relativeInternalHom W₂ Q.obj).ι
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
          ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
        rw [internalHomPrecomp_comp_local,
          show eX.inv.hom ≫ eX.hom.hom = 𝟙 X₂.obj from congrArg (·.hom) eX.inv_hom_id,
          internalHomPrecomp_id_local, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
        change (relativeInternalHomPrecompOfMarking eX.inv.hom hpresXinv Q ≫
          relativeInternalHomPrecompOfMarking eX.hom.hom hpresX Q) ≫
            (relativeInternalHom W₁ Q.obj).ι = 𝟙 _ ≫ (relativeInternalHom W₁ Q.obj).ι
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
          ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc]
        rw [internalHomPrecomp_comp_local,
          show eX.hom.hom ≫ eX.inv.hom = 𝟙 X₁.obj from congrArg (·.hom) eX.hom_inv_id,
          internalHomPrecomp_id_local, Category.comp_id, Category.id_comp] }
  let mid :
      internalHomQCat Y₂.obj Q.obj inferInstance ⟶
        relativeInternalHomQCat W₂ Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory X₂.obj Q.obj Q.property W₂) :=
    ObjectProperty.homMk (internalHomPrecompToRelative W₂ f₂.hom Q.obj hloc₂.inverts)
  have hmid_eq : IsBicategoricalEquivalence mid := by
    have hcomp : hAt₂.comparison =
        internalHomPrecompToRelative W₂ f₂.hom Q.obj hloc₂.inverts := by
      apply (cancel_mono (relativeInternalHom W₂ Q.obj).ι).1
      rw [hAt₂.comparison_comp_inclusion, internalHomPrecompToRelative_comp_inclusion]
    have hEq' :
        (ObjectProperty.homMk hAt₂.comparison :
          internalHomQCat Y₂.obj Q.obj hAt₂.sourceQuasicategory ⟶
            relativeInternalHomQCat W₂ Q.obj hAt₂.targetQuasicategory) = mid := by
      apply ObjectProperty.hom_ext SSet.Quasicategory
      exact hcomp
    rw [← hEq']
    exact hAt₂.isEquivalence
  refine ⟨{
    sourceQuasicategory := inferInstance
    targetQuasicategory :=
      @relativeInternalHom_quasicategory_of_quasicategory X₁.obj Q.obj Q.property W₁
    comparison := internalHomPrecompToRelative W₁ f₁.hom Q.obj hinv₁
    comparison_comp_inclusion := internalHomPrecompToRelative_comp_inclusion W₁ f₁.hom Q.obj hinv₁
    isEquivalence := ?_ }⟩
  have hfac :
      (ObjectProperty.homMk (internalHomPrecompToRelative W₁ f₁.hom Q.obj hinv₁) :
        internalHomQCat Y₁.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory X₁.obj Q.obj Q.property W₁)) =
        eDomQ.hom ≫ mid ≫ eCodQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    change internalHomPrecompToRelative W₁ f₁.hom Q.obj hinv₁ ≫
        (relativeInternalHom W₁ Q.obj).ι =
      (internalHomPrecomp eY.inv.hom Q.obj ≫
        internalHomPrecompToRelative W₂ f₂.hom Q.obj hloc₂.inverts ≫
          relativeInternalHomPrecompOfMarking eX.hom.hom hpresX Q) ≫
            (relativeInternalHom W₁ Q.obj).ι
    rw [internalHomPrecompToRelative_comp_inclusion, Category.assoc, Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc (internalHomPrecompToRelative _ _ _ _),
      internalHomPrecompToRelative_comp_inclusion]
    change internalHomPrecomp f₁.hom Q.obj =
      internalHomPrecomp eY.inv.hom Q.obj ≫
        (internalHomPrecomp f₂.hom Q.obj ≫ internalHomPrecomp eX.hom.hom Q.obj)
    rw [internalHomPrecomp_comp_local, internalHomPrecomp_comp_local]
    have hf₁ : f₁.hom = eX.hom.hom ≫ f₂.hom ≫ eY.inv.hom := by
      have hcomm_hom : f₁.hom ≫ eY.hom.hom = eX.hom.hom ≫ f₂.hom := congrArg (·.hom) hcomm
      have heY : eY.hom.hom ≫ eY.inv.hom = 𝟙 Y₁.obj := congrArg (·.hom) eY.hom_inv_id
      calc f₁.hom = f₁.hom ≫ 𝟙 Y₁.obj := (Category.comp_id _).symm
        _ = f₁.hom ≫ eY.hom.hom ≫ eY.inv.hom := by rw [← heY]
        _ = (f₁.hom ≫ eY.hom.hom) ≫ eY.inv.hom := (Category.assoc _ _ _).symm
        _ = (eX.hom.hom ≫ f₂.hom) ≫ eY.inv.hom := by rw [hcomm_hom]
        _ = eX.hom.hom ≫ f₂.hom ≫ eY.inv.hom := Category.assoc _ _ _
    rw [hf₁, Category.assoc]
  rw [hfac]
  exact IsBicategoricalEquivalence.comp
    (isBicategoricalEquivalence_of_strictIso eDomQ)
    (IsBicategoricalEquivalence.comp hmid_eq (isBicategoricalEquivalence_of_strictIso eCodQ))

/-- **Corner first-stage submarking localization from vertical arrow localization**:
for ANY corner pushout `hpo : IsPushout v v i' g'` (`v = δ 0` or `v = δ 1`), any
`ell : A ⟶ L`, and any marking `WV` on `Fun(Δ[1], A)` for which
`arrowVertexBaseChangeFirstMap v ell` satisfies `MappingQuasicategoryLocalizationProperty WV`,
`pushoutBaseChangeFirstMap hpo ell` unconditionally satisfies
`MappingQuasicategoryLocalizationProperty (cornerPullbackVerticalEdgeMarking WV)`! -/
theorem mappingLocalization_pushoutBaseChangeFirstMap_of_verticalLocalization
    {K : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})} [Mono v]
    {i' g' : (Δ[1] : SSet.{u}) ⟶ K} (hpo : IsPushout v v i' g')
    {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (WV : EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj))
    (hVert : MappingQuasicategoryLocalizationProperty WV (arrowVertexBaseChangeFirstMap v ell))
    (hhornA : ∀ (Q : SSet.QCat.{u}) (n : ℕ) (k : Fin (n + 1)) (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{u}) ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι (pullback.fst g (internalHomPrecomp v A.obj))) Q.obj) :
          internalHomQCat (pullback g (internalHomPrecomp v A.obj)) Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι (pullback.fst g (internalHomPrecomp v A.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (cornerPullbackVerticalEdgeMarking (i' := i') (g' := g') (A := A) WV)
      (pushoutBaseChangeFirstMap hpo ell) := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory (arrowVertexBaseChangeQCat v ell).obj :=
    (arrowVertexBaseChangeQCat v ell).property
  have _ : SSet.Quasicategory
      (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).obj :=
    (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).property
  let pA := internalHomPrecomp v A.obj
  let pL := internalHomPrecomp v L.obj
  let r0 := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let u := arrowVertexBaseChangeFirstMap v ell
  let q : (arrowVertexBaseChangeQCat v ell).obj ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj :=
    pullback.fst r0 pL
  have huq : u.hom ≫ q = pA := by
    dsimp only [u, q, arrowVertexBaseChangeFirstMap, pushoutBaseChangeFirstMap]
    exact pullback.lift_fst _ _ _
  have hLocPb :=
    functorRestriction_pullback_mappingLocalization_of_simplex_horn v A WV u hVert q hhornA
  let isoData := cornerFirstMapPullbackIso hpo ell
  have _ : SSet.InnerFibration (pullback.fst q pA) :=
    (qcatIsofibration_pullback_fst q pA (qcatIsofibration_functorQCatRestriction v A)).innerFibration
  have _ : SSet.InnerFibration (pullback.fst (u.hom ≫ q) pA) :=
    (qcatIsofibration_pullback_fst (u.hom ≫ q) pA
      (qcatIsofibration_functorQCatRestriction v A)).innerFibration
  have _ : SSet.Quasicategory (pullback q pA) :=
    SSet.quasicategory_of_innerFibration (pullback.fst q pA)
  have _ : SSet.Quasicategory (pullback (u.hom ≫ q) pA) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (u.hom ≫ q) pA)
  let X₂ : SSet.QCat.{u} := ⟨pullback (u.hom ≫ q) pA, inferInstance⟩
  let Y₂ : SSet.QCat.{u} := ⟨pullback q pA, inferInstance⟩
  let pb1Snd : pullback pA pA ⟶ (functorQCat (Δ[1] : SSet.{u}) A
      (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).obj := pullback.snd pA pA
  let pb2Fst : pullback (u.hom ≫ q) pA ⟶ ((ihom (Δ[1] : SSet.{u})).obj A.obj) :=
    pullback.fst (u.hom ≫ q) pA
  let swapDom : pullback pA pA ≅ pullback (u.hom ≫ q) pA :=
    { hom := pullback.lift pb1Snd (pullback.fst pA pA) (by
        rw [huq]; exact pullback.condition.symm)
      inv := pullback.lift (pullback.snd (u.hom ≫ q) pA) pb2Fst (by
        calc
          pullback.snd (u.hom ≫ q) pA ≫ pA
              = pullback.fst (u.hom ≫ q) pA ≫ (u.hom ≫ q) := pullback.condition.symm
          _ = pb2Fst ≫ pA := congrArg (pb2Fst ≫ ·) huq)
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd]
          exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst]
          exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp] }
  let swapCod : pullback pA q ≅ pullback q pA :=
    { hom := pullback.lift (pullback.snd pA q) (pullback.fst pA q) pullback.condition.symm
      inv := pullback.lift (pullback.snd q pA) (pullback.fst q pA) pullback.condition.symm
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp] }
  let codIsoHom : (pushoutBaseChangeQCat v v ell).obj ⟶ pullback pA q := isoData.codIso.hom
  let codIsoInv : pullback pA q ⟶ (pushoutBaseChangeQCat v v ell).obj := isoData.codIso.inv
  have hcodIso_hi : codIsoHom ≫ codIsoInv = 𝟙 (pushoutBaseChangeQCat v v ell).obj :=
    isoData.codIso.hom_inv_id
  have hcodIso_ih : codIsoInv ≫ codIsoHom = 𝟙 (pullback pA q) :=
    isoData.codIso.inv_hom_id
  let domIsoHom : (functorQCat K A (canonicalFunctorQuasicategory K A)).obj ⟶ pullback pA pA :=
    isoData.domIso.hom
  let domIsoInv : pullback pA pA ⟶ (functorQCat K A (canonicalFunctorQuasicategory K A)).obj :=
    isoData.domIso.inv
  have hdomIso_hi : domIsoHom ≫ domIsoInv = 𝟙 _ := isoData.domIso.hom_inv_id
  have hdomIso_ih : domIsoInv ≫ domIsoHom = 𝟙 _ := isoData.domIso.inv_hom_id
  let eX :
      functorQCat K A (canonicalFunctorQuasicategory K A) ≅ X₂ :=
    { hom := ObjectProperty.homMk (domIsoHom ≫ swapDom.hom)
      inv := ObjectProperty.homMk (swapDom.inv ≫ domIsoInv)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (domIsoHom ≫ swapDom.hom) ≫ (swapDom.inv ≫ domIsoInv) = 𝟙 _
        rw [Category.assoc, ← Category.assoc swapDom.hom, swapDom.hom_inv_id, Category.id_comp,
          hdomIso_hi]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (swapDom.inv ≫ domIsoInv) ≫ (domIsoHom ≫ swapDom.hom) = 𝟙 _
        rw [Category.assoc, ← Category.assoc domIsoInv, hdomIso_ih,
          Category.id_comp, swapDom.inv_hom_id] }
  let eY : pushoutBaseChangeQCat v v ell ≅ Y₂ :=
    { hom := ObjectProperty.homMk (codIsoHom ≫ swapCod.hom)
      inv := ObjectProperty.homMk (swapCod.inv ≫ codIsoInv)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (codIsoHom ≫ swapCod.hom) ≫ (swapCod.inv ≫ codIsoInv) = 𝟙 _
        rw [Category.assoc, ← Category.assoc swapCod.hom, swapCod.hom_inv_id, Category.id_comp,
          hcodIso_hi]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        change (swapCod.inv ≫ codIsoInv) ≫ (codIsoHom ≫ swapCod.hom) = 𝟙 _
        rw [Category.assoc, ← Category.assoc codIsoInv, hcodIso_ih,
          Category.id_comp, swapCod.inv_hom_id] }
  let f2 : pullback (u.hom ≫ q) pA ⟶ pullback q pA :=
    pullback.lift
      (pullback.fst (u.hom ≫ q) pA ≫ u.hom)
      (pullback.snd (u.hom ≫ q) pA)
      (by rw [Category.assoc]; exact pullback.condition)
  have hcomm :
      pushoutBaseChangeFirstMap hpo ell ≫ eY.hom =
        eX.hom ≫ (ObjectProperty.homMk f2 : X₂ ⟶ Y₂) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change (pushoutBaseChangeFirstMap hpo ell).hom ≫ (codIsoHom ≫ swapCod.hom) =
      (domIsoHom ≫ swapDom.hom) ≫ f2
    let pbLift : pullback pA pA ⟶ pullback pA q :=
      pullback.lift (pullback.fst pA pA) (pb1Snd ≫ u.hom)
        (by rw [Category.assoc, huq]; exact pullback.condition)
    have hisoComm :
        (pushoutBaseChangeFirstMap hpo ell).hom ≫ codIsoHom =
          domIsoHom ≫ pbLift :=
      isoData.comm
    rw [← Category.assoc, hisoComm, Category.assoc, Category.assoc]
    congr 1
    apply pullback.hom_ext
    · dsimp only [swapDom, swapCod, f2, pbLift]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_snd,
        Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
    · dsimp only [swapDom, swapCod, f2, pbLift]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_fst,
        Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hmark :
      ∀ e : ((ihom K).obj A.obj) _⦋1⦌,
        (cornerPullbackVerticalEdgeMarking (i' := i') (g' := g') (A := A) WV).marked e ↔
          (functorRestrictionPullbackMarking v A WV (u.hom ≫ q)).marked
            (eX.hom.hom.app (op ⦋1⦌) e) := by
    intro e
    have hfst :
        (eX.hom.hom ≫ pullback.fst (u.hom ≫ q) pA) = internalHomPrecomp g' A.obj := by
      change (domIsoHom ≫ swapDom.hom) ≫ pullback.fst (u.hom ≫ q) pA = _
      rw [Category.assoc, show swapDom.hom ≫ pullback.fst (u.hom ≫ q) pA = pullback.snd pA pA by
        dsimp only [swapDom]; exact pullback.lift_fst _ _ _]
      dsimp only [domIsoHom, isoData, cornerFirstMapPullbackIso]
      exact pullback.lift_snd _ _ _
    have hsnd :
        (eX.hom.hom ≫ pullback.snd (u.hom ≫ q) pA) = internalHomPrecomp i' A.obj := by
      change (domIsoHom ≫ swapDom.hom) ≫ pullback.snd (u.hom ≫ q) pA = _
      rw [Category.assoc, show swapDom.hom ≫ pullback.snd (u.hom ≫ q) pA = pullback.fst pA pA by
        dsimp only [swapDom]; exact pullback.lift_snd _ _ _]
      dsimp only [domIsoHom, isoData, cornerFirstMapPullbackIso]
      exact pullback.lift_fst _ _ _
    have h1 :
        (pullback.fst (u.hom ≫ q) (internalHomPrecomp v A.obj)).app (op ⦋1⦌)
            (eX.hom.hom.app (op ⦋1⦌) e) =
          (internalHomPrecomp g' A.obj).app (op ⦋1⦌) e :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op ⦋1⦌)) e
    have h2 :
        (pullback.snd (u.hom ≫ q) (internalHomPrecomp v A.obj)).app (op ⦋1⦌)
            (eX.hom.hom.app (op ⦋1⦌) e) =
          (internalHomPrecomp i' A.obj).app (op ⦋1⦌) e :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hsnd (op ⦋1⦌)) e
    dsimp only [cornerPullbackVerticalEdgeMarking, functorRestrictionPullbackMarking]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨h1.symm ▸ a, h2.symm ▸ b⟩, fun ⟨a, b⟩ ↦ ⟨h1 ▸ a, h2 ▸ b⟩⟩
  exact mappingLocalization_of_strictIso_comm eX eY hcomm hmark hLocPb

set_option maxHeartbeats 800000 in
/-- **Simplicial 2-simplex factorization for corner vertical markings**:
if `WV` is a strictly vertical submarking on `Fun(Δ[1], A)` over `v : Δ[0] ⟶ Δ[1]` (meaning
every `WV`-marked edge is pointwise `W`-marked and its `internalHomPrecomp v A.obj`-image is
degenerate `σ 0 x`), and every vertex of `K` lies in the image of `i'` or `g'`, then **every**
functor `F : Fun(K, A) ⟶ Q` inverting `pointwiseEdgeMarking K W` automatically inverts
`cornerPullbackVerticalEdgeMarking WV`! -/
theorem invertsMarkedEdges_cornerPullbackVertical_of_inverts_pointwise
    {K : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})} [Mono v]
    {i' g' : (Δ[1] : SSet.{u}) ⟶ K} (hpo : IsPushout v v i' g')
    (hVertSurj : ∀ k : K _⦋0⦌,
      (∃ a : (Δ[1] : SSet.{u}) _⦋0⦌, i'.app (op ⦋0⦌) a = k) ∨
      (∃ b : (Δ[1] : SSet.{u}) _⦋0⦌, g'.app (op ⦋0⦌) b = k))
    {A : SSet.QCat.{u}} {W : EdgeMarking A.obj}
    {WV : EdgeMarking ((ihom (Δ[1] : SSet.{u})).obj A.obj)}
    (hWV_pt : ∀ e, WV.marked e → (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e)
    (hWV_deg : ∀ e, WV.marked e →
      ∃ x : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌,
        (internalHomPrecomp v A.obj).app (op ⦋1⦌) e =
          ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1) x)
    (Q : SSet.QCat.{u}) (F : ((ihom K).obj A.obj) ⟶ Q.obj)
    (hF : InvertsMarkedEdges (pointwiseEdgeMarking K W) F) :
    InvertsMarkedEdges (cornerPullbackVerticalEdgeMarking (i' := i') (g' := g') (A := A) WV) F := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  let pA := internalHomPrecomp v A.obj
  let hpbA := ihom_isPullback_of_isPushout hpo A.obj
  let domIso : ((ihom K).obj A.obj) ≅ pullback pA pA :=
    { hom := pullback.lift (internalHomPrecomp i' A.obj) (internalHomPrecomp g' A.obj) hpbA.w
      inv := hpbA.lift (pullback.fst pA pA) (pullback.snd pA pA) pullback.condition
      hom_inv_id := by
        apply hpbA.hom_ext
        · rw [Category.assoc, hpbA.lift_fst, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, hpbA.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, hpbA.lift_fst, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, hpbA.lift_snd, Category.id_comp] }
  have _ : SSet.InnerFibration (pullback.fst pA pA) :=
    (qcatIsofibration_pullback_fst pA pA (qcatIsofibration_functorQCatRestriction v A)).innerFibration
  have _ : SSet.Quasicategory (pullback pA pA) :=
    SSet.quasicategory_of_innerFibration (pullback.fst pA pA)
  intro e ⟨he_g, he_i_equiv⟩
  let e₁ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := (internalHomPrecomp i' A.obj).app (op ⦋1⦌) e
  let e₂ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := (internalHomPrecomp g' A.obj).app (op ⦋1⦌) e
  obtain ⟨x, hx⟩ := hWV_deg e₂ he_g
  have hpA_e1_eq_e2 : pA.app (op ⦋1⦌) e₁ = pA.app (op ⦋1⦌) e₂ :=
    sset_hom_eq_apply hpbA.w (op ⦋1⦌) e
  have hpA_e1 : pA.app (op ⦋1⦌) e₁ = ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1) x :=
    hpA_e1_eq_e2.trans hx
  -- Build the 2-simplex `(σ 1 e₁, σ 0 e₂)` in `pullback pA pA`.
  let t₁ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁
  let t₂ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₂
  have ht_match :
      SSet.yonedaEquiv.symm t₁ ≫ pA = SSet.yonedaEquiv.symm t₂ ≫ pA := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 : pA.app (op ⦋2⦌) t₁ =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (1 : Fin 2) (pA.app (op ⦋1⦌) e₁) :=
      sset_hom_map_apply pA (SimplexCategory.σ (1 : Fin 2)).op e₁
    have h2 : pA.app (op ⦋2⦌) t₂ =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 2) (pA.app (op ⦋1⦌) e₂) :=
      sset_hom_map_apply pA (SimplexCategory.σ (0 : Fin 2)).op e₂
    rw [h1, h2, hpA_e1, hx]
    have hsimp :
        (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)) =
          (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)) := by
      ext i; fin_cases i <;> rfl
    change (((ihom (Δ[0] : SSet.{u})).obj A.obj).map
        (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)).op) x =
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).map
        (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)).op) x
    rw [hsimp]
  let T_pb : (pullback pA pA) _⦋2⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm t₁) (SSet.yonedaEquiv.symm t₂) ht_match)
  let T : ((ihom K).obj A.obj) _⦋2⦌ := domIso.inv.app (op ⦋2⦌) T_pb
  -- Helper for evaluating faces of `T` on legs `i'` and `g'`.
  have hT_i' : (internalHomPrecomp i' A.obj).app (op ⦋2⦌) T = t₁ := by
    have hcomp : domIso.inv ≫ internalHomPrecomp i' A.obj = pullback.fst pA pA :=
      hpbA.lift_fst _ _ _
    have h1 : (internalHomPrecomp i' A.obj).app (op ⦋2⦌) T =
        (pullback.fst pA pA).app (op ⦋2⦌) T_pb :=
      sset_hom_eq_apply hcomp (op ⦋2⦌) T_pb
    rw [h1]
    change (pullback.fst pA pA).app (op ⦋2⦌) (SSet.yonedaEquiv _) = t₁
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hT_g' : (internalHomPrecomp g' A.obj).app (op ⦋2⦌) T = t₂ := by
    have hcomp : domIso.inv ≫ internalHomPrecomp g' A.obj = pullback.snd pA pA :=
      hpbA.lift_snd _ _ _
    have h1 : (internalHomPrecomp g' A.obj).app (op ⦋2⦌) T =
        (pullback.snd pA pA).app (op ⦋2⦌) T_pb :=
      sset_hom_eq_apply hcomp (op ⦋2⦌) T_pb
    rw [h1]
    change (pullback.snd pA pA).app (op ⦋2⦌) (SSet.yonedaEquiv _) = t₂
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  -- Face `d₁(T) = e`.
  have hT_d1 : ((ihom K).obj A.obj).δ (1 : Fin 3) T = e := by
    apply SSet.yonedaEquiv.symm.injective
    apply hpbA.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (internalHomPrecomp i' A.obj).app (op ⦋1⦌) (((ihom K).obj A.obj).δ (1 : Fin 3) T) = e₁
      rw [sset_hom_delta_apply (internalHomPrecomp i' A.obj) (1 : Fin 3) T, hT_i']
      exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e₁
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (internalHomPrecomp g' A.obj).app (op ⦋1⦌) (((ihom K).obj A.obj).δ (1 : Fin 3) T) = e₂
      rw [sset_hom_delta_apply (internalHomPrecomp g' A.obj) (1 : Fin 3) T, hT_g']
      exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e₂
  -- Face `d₂(T)` is an `EdgeIsEquivalence` in `Fun(K, A)` (both legs are equivalences).
  have hT_d2_equiv : EdgeIsEquivalence (SSet.Edge.mk' (((ihom K).obj A.obj).δ (2 : Fin 3) T)) := by
    have hd2_pb : EdgeIsEquivalence (SSet.Edge.mk' (domIso.hom.app (op ⦋1⦌)
        (((ihom K).obj A.obj).δ (2 : Fin 3) T))) := by
      have _ : SSet.Quasicategory
          (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A)).obj :=
        quasicategory_ihom
      apply edgeIsEquivalence_pullback_functorRestriction
        (X := functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory (Δ[1] : SSet.{u}) A))
        (L := A) v pA
      · have hfst : (pullback.fst pA pA).app (op ⦋1⦌)
            (domIso.hom.app (op ⦋1⦌) (((ihom K).obj A.obj).δ (2 : Fin 3) T)) = e₁ := by
          have hc : domIso.hom ≫ pullback.fst pA pA = internalHomPrecomp i' A.obj :=
            pullback.lift_fst _ _ _
          have h1 := sset_hom_eq_apply hc (op ⦋1⦌)
            (((ihom K).obj A.obj).δ (2 : Fin 3) T)
          change (domIso.hom ≫ pullback.fst pA pA).app (op ⦋1⦌) _ = _
          rw [h1, sset_hom_delta_apply (internalHomPrecomp i' A.obj) (2 : Fin 3) T, hT_i']
          exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e₁
        exact edgeIsEquivalence_of_edge_eq_local he_i_equiv hfst.symm
      · have hsnd : (pullback.snd pA pA).app (op ⦋1⦌)
            (domIso.hom.app (op ⦋1⦌) (((ihom K).obj A.obj).δ (2 : Fin 3) T)) =
            ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
              (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e₂) := by
          have hc : domIso.hom ≫ pullback.snd pA pA = internalHomPrecomp g' A.obj :=
            pullback.lift_snd _ _ _
          have h1 := sset_hom_eq_apply hc (op ⦋1⦌)
            (((ihom K).obj A.obj).δ (2 : Fin 3) T)
          change (domIso.hom ≫ pullback.snd pA pA).app (op ⦋1⦌) _ = _
          rw [h1, sset_hom_delta_apply (internalHomPrecomp g' A.obj) (2 : Fin 3) T, hT_g']
          exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_of_gt
            (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e₂
        exact edgeIsEquivalence_of_edge_eq_local
          (edgeIsEquivalence_id (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e₂))
          hsnd.symm
    have hback := hd2_pb.map domIso.inv
    refine edgeIsEquivalence_of_edge_eq_local hback ?_
    rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge]
    exact sset_iso_hom_inv_apply domIso (op ⦋1⦌) _
  -- Face `d₀(T)` is in `pointwiseEdgeMarking K W` (`i'`-leg is degenerate, `g'`-leg is `e₂`).
  have hT_d0_marked : (pointwiseEdgeMarking K W).marked (((ihom K).obj A.obj).δ (0 : Fin 3) T) := by
    intro k
    rcases hVertSurj k with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hev :
          (internalHomEvaluationAtVertex K A.obj (i'.app (op ⦋0⦌) a)).app (op ⦋1⦌)
            (((ihom K).obj A.obj).δ (0 : Fin 3) T) =
          A.obj.σ (0 : Fin 1)
            ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj a).app (op ⦋0⦌)
              (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e₁)) := by
        have hcomp := internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) i' a
        have h1 := sset_hom_eq_apply hcomp.symm (op ⦋1⦌)
          (((ihom K).obj A.obj).δ (0 : Fin 3) T)
        rw [h1]
        change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj a).app (op ⦋1⦌)
            ((internalHomPrecomp i' A.obj).app (op ⦋1⦌) (((ihom K).obj A.obj).δ (0 : Fin 3) T)) = _
        rw [sset_hom_delta_apply (internalHomPrecomp i' A.obj) (0 : Fin 3) T, hT_i']
        have hd0 : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 3) t₁ =
            ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
              (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e₁) :=
          ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_of_le
            (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e₁
        rw [hd0]
        exact sset_hom_map_apply
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj a)
          (SimplexCategory.σ (0 : Fin 1)).op _
      rw [hev]
      exact W.id_marked _
    · have hev :
          (internalHomEvaluationAtVertex K A.obj (g'.app (op ⦋0⦌) b)).app (op ⦋1⦌)
            (((ihom K).obj A.obj).δ (0 : Fin 3) T) =
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj b).app (op ⦋1⦌) e₂ := by
        have hcomp := internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) g' b
        have h1 := sset_hom_eq_apply hcomp.symm (op ⦋1⦌)
          (((ihom K).obj A.obj).δ (0 : Fin 3) T)
        rw [h1]
        change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj b).app (op ⦋1⦌)
            ((internalHomPrecomp g' A.obj).app (op ⦋1⦌) (((ihom K).obj A.obj).δ (0 : Fin 3) T)) = _
        rw [sset_hom_delta_apply (internalHomPrecomp g' A.obj) (0 : Fin 3) T, hT_g']
        have hd0 : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 3) t₂ = e₂ :=
          ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e₂
        rw [hd0]
      rw [hev]
      exact hWV_pt e₂ he_g b
  -- 2-out-of-3 on `F(T)` in `Q` gives `EdgeIsEquivalence (F(e))`.
  have hFT_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) T))) := by
    have hnat : Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) T) =
        F.app (op ⦋1⦌) (((ihom K).obj A.obj).δ (2 : Fin 3) T) :=
      (sset_hom_map_apply F (SimplexCategory.δ (2 : Fin 3)).op T).symm
    exact edgeIsEquivalence_of_edge_eq_local (hT_d2_equiv.map F)
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, hnat])
  have hFT_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) T))) := by
    have hnat : Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) T) =
        F.app (op ⦋1⦌) (((ihom K).obj A.obj).δ (0 : Fin 3) T) :=
      (sset_hom_map_apply F (SimplexCategory.δ (0 : Fin 3)).op T).symm
    exact edgeIsEquivalence_of_edge_eq_local (hF _ hT_d0_marked)
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, hnat])
  have hFT_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) T))) :=
    edgeIsEquivalence_d1_of_d2_d0_local (F.app (op ⦋2⦌) T) hFT_d2 hFT_d0
  have hnat1 : Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) T) = F.app (op ⦋1⦌) e := by
    rw [← hT_d1]
    exact (sset_hom_map_apply F (SimplexCategory.δ (1 : Fin 3)).op T).symm
  exact edgeIsEquivalence_of_edge_eq_local hFT_d1
    (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge, hnat1])

/-- Helper identifying `internalHomPrecomp ((unitHomEquiv K).symm x) ≫ functorQCatUnitIso.hom`
with `internalHomEvaluationAtVertex K A x`. -/
private lemma internalHomPrecomp_comp_unitIso_eq_eval (K : SSet.{u}) (A : SSet.QCat.{u})
    (x : K _⦋0⦌) :
    internalHomPrecomp ((SSet.unitHomEquiv K).symm x) A.obj ≫
      ((functorQCatUnitIso A).hom.hom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj) =
      internalHomEvaluationAtVertex K A.obj x := by
  dsimp only [internalHomEvaluationAtVertex, internalHomPrecomp]
  have hunit : ((functorQCatUnitIso A).hom.hom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj) =
      (MonoidalCategory.leftUnitor _).inv ≫ (ihom.ev (𝟙_ SSet.{u})).app A.obj := rfl
  have hpre : (𝟙_ SSet.{u}) ◁ (MonoidalClosed.pre ((SSet.unitHomEquiv K).symm x)).app A.obj ≫
      (ihom.ev (𝟙_ SSet.{u})).app A.obj =
      ((SSet.unitHomEquiv K).symm x) ▷ ((ihom K).obj A.obj) ≫ (ihom.ev K).app A.obj := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_pre]
  rw [hunit, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
    hpre, MonoidalCategory.tensorHom_id]

private lemma qcatArrowCod_eq_eval_one (A : SSet.QCat.{u}) :
    (qcatArrowCod A).hom =
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  have hpt : EnrichedMappingCylinder.standardIntervalOne.{u} =
      (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.stdSimplex.ext
    intro i; fin_cases i; rfl
  change internalHomPrecomp EnrichedMappingCylinder.standardIntervalOne.{u} A.obj ≫
      ((functorQCatUnitIso A).hom.hom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj) = _
  rw [hpt]
  exact internalHomPrecomp_comp_unitIso_eq_eval (Δ[1] : SSet.{u}) A
    (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))

private lemma qcatArrowDom_eq_eval_zero (A : SSet.QCat.{u}) :
    (qcatArrowDom A).hom =
      internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  have hpt : EnrichedMappingCylinder.standardIntervalZero.{u} =
      (SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
    apply (SSet.unitHomEquiv (Δ[1] : SSet.{u})).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.stdSimplex.ext
    intro i; fin_cases i; rfl
  change internalHomPrecomp EnrichedMappingCylinder.standardIntervalZero.{u} A.obj ≫
      ((functorQCatUnitIso A).hom.hom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj) = _
  rw [hpt]
  exact internalHomPrecomp_comp_unitIso_eq_eval (Δ[1] : SSet.{u}) A
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))

set_option maxHeartbeats 400000 in
/-- Helper: every `verticalTargetEdgeMarking`-marked edge has degenerate `δ 0`-restriction in
`Fun(Δ[0], A)`. -/
private lemma verticalTargetEdgeMarking_precomp_delta0_deg
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (e : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌)
    (he : (verticalTargetEdgeMarking A.obj W).marked e) :
    ∃ x : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌,
      (internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj).app (op ⦋1⦌) e =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1) x := by
  obtain ⟨_, z, hz⟩ := he
  refine ⟨(ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z, ?_⟩
  have hinj : Function.Injective ((ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)) :=
    Function.LeftInverse.injective (g := (ihomDeltaZeroUnitIso A).inv.app (op ⦋1⦌))
      (fun s ↦ sset_iso_hom_inv_apply (ihomDeltaZeroUnitIso A) (op ⦋1⦌) s)
  apply hinj
  have hL : (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
      ((internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2)) A.obj).app (op ⦋1⦌) e) =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) e := by
    have hcomp := (internalHomPrecomp_delta0_comp_unitIso A).trans (qcatArrowCod_eq_eval_one A)
    exact sset_hom_eq_apply hcomp (op ⦋1⦌) e
  have hR : (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) =
      A.obj.σ (0 : Fin 1) z := by
    have hnat :
        (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
          (((ihom (Δ[0] : SSet.{u})).obj A.obj).map (SimplexCategory.σ (0 : Fin 1)).op
            ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) =
        A.obj.map (SimplexCategory.σ (0 : Fin 1)).op
          ((ihomDeltaZeroUnitIso A).hom.app (op ⦋0⦌)
            ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) :=
      sset_hom_map_apply (ihomDeltaZeroUnitIso A).hom (SimplexCategory.σ (0 : Fin 1)).op
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)
    change (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).map (SimplexCategory.σ (0 : Fin 1)).op
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) = _
    rw [hnat]
    have hcancel : (ihomDeltaZeroUnitIso A).hom.app (op ⦋0⦌)
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z) = z :=
      sset_iso_inv_hom_apply (ihomDeltaZeroUnitIso A) (op ⦋0⦌) z
    rw [hcancel]
    rfl
  rw [hL, hR, hz]

set_option maxHeartbeats 400000 in
/-- Helper: every `verticalSourceEdgeMarking`-marked edge has degenerate `δ 1`-restriction in
`Fun(Δ[0], A)`. -/
private lemma verticalSourceEdgeMarking_precomp_delta1_deg
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj)
    (e : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌)
    (he : (verticalSourceEdgeMarking A.obj W).marked e) :
    ∃ x : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌,
      (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj).app (op ⦋1⦌) e =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1) x := by
  obtain ⟨⟨z, hz⟩, _⟩ := he
  refine ⟨(ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z, ?_⟩
  have hinj : Function.Injective ((ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)) :=
    Function.LeftInverse.injective (g := (ihomDeltaZeroUnitIso A).inv.app (op ⦋1⦌))
      (fun s ↦ sset_iso_hom_inv_apply (ihomDeltaZeroUnitIso A) (op ⦋1⦌) s)
  apply hinj
  have hL : (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
      ((internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj).app (op ⦋1⦌) e) =
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) e := by
    have hcomp := (internalHomPrecomp_delta1_comp_unitIso A).trans (qcatArrowDom_eq_eval_zero A)
    exact sset_hom_eq_apply hcomp (op ⦋1⦌) e
  have hR : (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) =
      A.obj.σ (0 : Fin 1) z := by
    have hnat :
        (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
          (((ihom (Δ[0] : SSet.{u})).obj A.obj).map (SimplexCategory.σ (0 : Fin 1)).op
            ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) =
        A.obj.map (SimplexCategory.σ (0 : Fin 1)).op
          ((ihomDeltaZeroUnitIso A).hom.app (op ⦋0⦌)
            ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) :=
      sset_hom_map_apply (ihomDeltaZeroUnitIso A).hom (SimplexCategory.σ (0 : Fin 1)).op
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)
    change (ihomDeltaZeroUnitIso A).hom.app (op ⦋1⦌)
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).map (SimplexCategory.σ (0 : Fin 1)).op
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z)) = _
    rw [hnat]
    have hcancel : (ihomDeltaZeroUnitIso A).hom.app (op ⦋0⦌)
        ((ihomDeltaZeroUnitIso A).inv.app (op ⦋0⦌) z) = z :=
      sset_iso_inv_hom_apply (ihomDeltaZeroUnitIso A) (op ⦋0⦌) z
    rw [hcancel]
    rfl
  rw [hL, hR, hz]

local instance : Category.{0} PullbackCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingCospan

local instance : Category.{0} PushoutCornerIndex.{u} :=
  CategoryTheory.uliftCategory WalkingSpan

/-- Every vertex of `PullbackCornerShape.{u}` lies in the image of either the left or right leg. -/
private lemma pullbackCornerShape_vertex_surj (k : PullbackCornerShape.{u} _⦋0⦌) :
    (∃ a : (Δ[1] : SSet.{u}) _⦋0⦌,
      pullbackCornerLeftInclusion.{u}.app (op ⦋0⦌) a = k) ∨
    (∃ b : (Δ[1] : SSet.{u}) _⦋0⦌,
      pullbackCornerRightInclusion.{u}.app (op ⦋0⦌) b = k) := by
  rcases h : k.obj (0 : Fin 1) with ⟨w⟩
  cases w with
  | none =>
    left
    refine ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), ?_⟩
    apply ComposableArrows.ext₀
    exact h.symm
  | some p =>
    cases p with
    | left =>
      left
      refine ⟨SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2), ?_⟩
      apply ComposableArrows.ext₀
      exact h.symm
    | right =>
      right
      refine ⟨SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2), ?_⟩
      apply ComposableArrows.ext₀
      exact h.symm

/-- Every vertex of `PushoutCornerShape.{u}` lies in the image of either the left or right leg. -/
private lemma pushoutCornerShape_vertex_surj (k : PushoutCornerShape.{u} _⦋0⦌) :
    (∃ a : (Δ[1] : SSet.{u}) _⦋0⦌,
      pushoutCornerLeftInclusion.{u}.app (op ⦋0⦌) a = k) ∨
    (∃ b : (Δ[1] : SSet.{u}) _⦋0⦌,
      pushoutCornerRightInclusion.{u}.app (op ⦋0⦌) b = k) := by
  rcases h : k.obj (0 : Fin 1) with ⟨w⟩
  cases w with
  | none =>
    left
    refine ⟨SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2), ?_⟩
    apply ComposableArrows.ext₀
    exact h.symm
  | some p =>
    cases p with
    | left =>
      left
      refine ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), ?_⟩
      apply ComposableArrows.ext₀
      exact h.symm
    | right =>
      right
      refine ⟨SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2), ?_⟩
      apply ComposableArrows.ext₀
      exact h.symm

/-- **`hPbFirst` discharge from vertical-target arrow localization and corner base-change
marking reflection**: reduces `IsWLocalizationEquivalence` for
`pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1} directDGCoherentNerveToLocalizedQCatMap`
to `hVertTarget` and `hReflectPb` (with `hhorn` discharged unconditionally via Section 1!). -/
theorem directDG_pullbackCorner_firstMap_isWLocalizationEquivalence_of_verticalTarget_and_reflection
    (hVertTarget : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflectPb : ∀ (Q : SSet.QCat.{1})
      (F : (pushoutBaseChangeQCat
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
        ((pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (pushoutBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges) :=
  isWLocalizationEquivalence_of_inverts_submarking_localization_and_reflection
    (invertsMarkedEdges_cornerPullbackVertical_of_inverts_pointwise
      pullbackCornerShape_isPushout.{1}
      pullbackCornerShape_vertex_surj.{1}
      (verticalTargetEdgeMarking_le_pointwise directDGQCatEdgeMarking)
      (verticalTargetEdgeMarking_precomp_delta0_deg
        directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking))
    (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
      directDGCoherentNerveToLocalizedQCatMap)
    (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
      directDGQCat_invertsMarkedEdges)
    (mappingLocalization_pushoutBaseChangeFirstMap_of_verticalLocalization
      pullbackCornerShape_isPushout.{1}
      directDGCoherentNerveToLocalizedQCatMap
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      hVertTarget
      (cornerFirstStage_internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
        directDGHomotopyCoherentNerveQCat))
    hReflectPb

/-- **`hPoFirst` discharge from vertical-source arrow localization and corner base-change
marking reflection**: reduces `IsWLocalizationEquivalence` for
`pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1} directDGCoherentNerveToLocalizedQCatMap`
to `hVertSource` and `hReflectPo` (with `hhorn` discharged unconditionally via Section 1!). -/
theorem directDG_pushoutCorner_firstMap_isWLocalizationEquivalence_of_verticalSource_and_reflection
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hReflectPo : ∀ (Q : SSet.QCat.{1})
      (F : (pushoutBaseChangeQCat
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj),
      InvertsMarkedEdges (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
        ((pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
          directDGCoherentNerveToLocalizedQCatMap).hom ≫ F) →
      InvertsMarkedEdges
        (pushoutBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges) :=
  isWLocalizationEquivalence_of_inverts_submarking_localization_and_reflection
    (invertsMarkedEdges_cornerPullbackVertical_of_inverts_pointwise
      pushoutCornerShape_isPushout.{1}
      pushoutCornerShape_vertex_surj.{1}
      (verticalSourceEdgeMarking_le_pointwise directDGQCatEdgeMarking)
      (verticalSourceEdgeMarking_precomp_delta1_deg
        directDGHomotopyCoherentNerveQCat directDGQCatEdgeMarking))
    (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
      directDGCoherentNerveToLocalizedQCatMap)
    (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
      directDGQCat_invertsMarkedEdges)
    (mappingLocalization_pushoutBaseChangeFirstMap_of_verticalLocalization
      pushoutCornerShape_isPushout.{1}
      directDGCoherentNerveToLocalizedQCatMap
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      hVertSource
      (cornerFirstStage_internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
        directDGHomotopyCoherentNerveQCat))
    hReflectPo

end CornerFirstStageFromVertical

/-! ## Section 3: Iterated-Arrow First-Stage Reduction (`hIterFirst`) & `SquareShape` Closure -/

section IteratedArrowFirstStage

/-- Forward currying swap morphism `(ihom K₁).obj ((ihom K₂).obj X) ⟶ (ihom K₂).obj ((ihom K₁).obj X)`. -/
private def ihomSwapHom (K₁ K₂ X : SSet.{u}) :
    ((ihom K₁).obj ((ihom K₂).obj X)) ⟶ ((ihom K₂).obj ((ihom K₁).obj X)) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
      (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
      (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
      K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
      (ihom.ev K₂).app X))

private lemma ihomSwapHom_comp_swap (K₁ K₂ X : SSet.{u}) :
    ihomSwapHom K₁ K₂ X ≫ ihomSwapHom K₂ K₁ X = 𝟙 ((ihom K₁).obj ((ihom K₂).obj X)) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  let f : ((ihom K₁).obj ((ihom K₂).obj X)) ⟶ ((ihom K₂).obj ((ihom K₁).obj X)) :=
    ihomSwapHom K₁ K₂ X
  change K₂ ◁ (K₁ ◁ f) ≫ MonoidalClosed.uncurry (MonoidalClosed.uncurry (ihomSwapHom K₂ K₁ X)) = _
  dsimp only [ihomSwapHom]
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have h1 : K₁ ◁ (K₂ ◁ f) ≫ K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X =
      (α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
        (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
        (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
        K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
        (ihom.ev K₂).app X := by
    rw [← Category.assoc (K₁ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
    have hu : MonoidalClosed.uncurry (MonoidalClosed.uncurry f) =
        (α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
          (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
          (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
          (ihom.ev K₂).app X := by
      dsimp only [f, ihomSwapHom]
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    simpa [MonoidalClosed.uncurry_eq] using hu
  have hL :
      K₂ ◁ (K₁ ◁ f) ≫
        (α_ K₂ K₁ ((ihom K₂).obj ((ihom K₁).obj X))).inv ≫
          (β_ K₂ K₁).hom ▷ ((ihom K₂).obj ((ihom K₁).obj X)) ≫
          (α_ K₁ K₂ ((ihom K₂).obj ((ihom K₁).obj X))).hom ≫
          K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫
          (ihom.ev K₁).app X =
      K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right K₂ K₁ f,
      Category.assoc, ← Category.assoc ((K₂ ⊗ K₁) ◁ f),
      MonoidalCategory.whisker_exchange (β_ K₂ K₁).hom f, Category.assoc,
      ← Category.assoc ((K₁ ⊗ K₂) ◁ f), MonoidalCategory.associator_naturality_right K₁ K₂ f,
      Category.assoc, ← Category.assoc (K₁ ◁ (K₂ ◁ f)), Category.assoc (K₁ ◁ (K₂ ◁ f)), h1]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  rw [hL]
  simp [MonoidalClosed.uncurry_eq]

/-- Strict currying swap isomorphism `(ihom K₁).obj ((ihom K₂).obj X) ≅ (ihom K₂).obj ((ihom K₁).obj X)`
in `SSet.{u}`, natural in `K₁`, `K₂`, and `X`. -/
def ihomSwapIso (K₁ K₂ X : SSet.{u}) :
    ((ihom K₁).obj ((ihom K₂).obj X)) ≅ ((ihom K₂).obj ((ihom K₁).obj X)) :=
  { hom := ihomSwapHom K₁ K₂ X
    inv := ihomSwapHom K₂ K₁ X
    hom_inv_id := ihomSwapHom_comp_swap K₁ K₂ X
    inv_hom_id := ihomSwapHom_comp_swap K₂ K₁ X }

/-- Naturality of `ihomSwapIso` in `X`. -/
private lemma ihomSwapIso_hom_naturality_obj (K₁ K₂ : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihomSwapIso K₁ K₂ X).hom ≫ (ihom K₂).map ((ihom K₁).map f) =
      (ihom K₁).map ((ihom K₂).map f) ≫ (ihomSwapIso K₁ K₂ Y).hom := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  dsimp only [ihomSwapIso, ihomSwapHom]
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  have hev1 : K₁ ◁ (ihom K₁).map ((ihom K₂).map f) ≫ (ihom.ev K₁).app ((ihom K₂).obj Y) =
      (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom K₂).map f :=
    (ihom.ev K₁).naturality ((ihom K₂).map f)
  have hev2 : K₂ ◁ (ihom K₂).map f ≫ (ihom.ev K₂).app Y = (ihom.ev K₂).app X ≫ f :=
    (ihom.ev K₂).naturality f
  let g := (ihom K₁).map ((ihom K₂).map f)
  symm
  calc
    K₁ ◁ (K₂ ◁ g) ≫ (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
        K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj Y) ≫ (ihom.ev K₂).app Y
        = (K₁ ◁ (K₂ ◁ g) ≫ (α_ K₁ K₂ _).inv) ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
            K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj Y) ≫ (ihom.ev K₂).app Y := by
          simp only [Category.assoc]
    _ = (α_ K₁ K₂ _).inv ≫ ((K₁ ⊗ K₂) ◁ g ≫ (β_ K₁ K₂).hom ▷ _) ≫ (α_ K₂ K₁ _).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj Y) ≫ (ihom.ev K₂).app Y := by
          rw [MonoidalCategory.associator_inv_naturality_right K₁ K₂ g]
          simp only [Category.assoc]
    _ = (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ ((K₂ ⊗ K₁) ◁ g ≫ (α_ K₂ K₁ _).hom) ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj Y) ≫ (ihom.ev K₂).app Y := by
          rw [MonoidalCategory.whisker_exchange (β_ K₁ K₂).hom g]
          simp only [Category.assoc]
    _ = (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
          K₂ ◁ (K₁ ◁ g ≫ (ihom.ev K₁).app ((ihom K₂).obj Y)) ≫ (ihom.ev K₂).app Y := by
          rw [MonoidalCategory.associator_naturality_right K₂ K₁ g,
            MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]
    _ = (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (K₂ ◁ (ihom K₂).map f ≫ (ihom.ev K₂).app Y) := by
          rw [hev1, MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]
    _ = ((α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X) ≫ f := by
          rw [hev2]
          simp only [Category.assoc]

/-- Naturality of `ihomSwapIso` in `K₁` (contravariant precomposition). -/
private lemma ihomSwapIso_hom_naturality_fst {K₁ K₁' : SSet.{u}} (v : K₁ ⟶ K₁')
    (K₂ X : SSet.{u}) :
    (ihomSwapIso K₁' K₂ X).hom ≫ (ihom K₂).map (internalHomPrecomp v X) =
      internalHomPrecomp v ((ihom K₂).obj X) ≫ (ihomSwapIso K₁ K₂ X).hom := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  dsimp only [ihomSwapIso, ihomSwapHom, internalHomPrecomp]
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  let c : K₂ ⊗ ((ihom K₁').obj ((ihom K₂).obj X)) ⟶ ((ihom K₁').obj X) :=
    MonoidalClosed.curry
      ((α_ K₁' K₂ ((ihom K₁').obj ((ihom K₂).obj X))).inv ≫
        (β_ K₁' K₂).hom ▷ ((ihom K₁').obj ((ihom K₂).obj X)) ≫
        (α_ K₂ K₁' ((ihom K₁').obj ((ihom K₂).obj X))).hom ≫
        K₂ ◁ (ihom.ev K₁').app ((ihom K₂).obj X) ≫
        (ihom.ev K₂).app X)
  have hLHS :
      K₁ ◁ c ≫ v ▷ ((ihom K₁').obj X) ≫ (ihom.ev K₁').app X =
      (α_ K₁ K₂ ((ihom K₁').obj ((ihom K₂).obj X))).inv ≫
        (β_ K₁ K₂).hom ▷ ((ihom K₁').obj ((ihom K₂).obj X)) ≫
        (α_ K₂ K₁ ((ihom K₁').obj ((ihom K₂).obj X))).hom ≫
        K₂ ◁ (v ▷ ((ihom K₁').obj ((ihom K₂).obj X))) ≫
        K₂ ◁ (ihom.ev K₁').app ((ihom K₂).obj X) ≫
        (ihom.ev K₂).app X := by
    rw [← Category.assoc, MonoidalCategory.whisker_exchange v c, Category.assoc]
    have hev : K₁' ◁ c ≫ (ihom.ev K₁').app X =
      (α_ K₁' K₂ ((ihom K₁').obj ((ihom K₂).obj X))).inv ≫
        (β_ K₁' K₂).hom ▷ ((ihom K₁').obj ((ihom K₂).obj X)) ≫
        (α_ K₂ K₁' ((ihom K₁').obj ((ihom K₂).obj X))).hom ≫
        K₂ ◁ (ihom.ev K₁').app ((ihom K₂).obj X) ≫
        (ihom.ev K₂).app X := by
      dsimp only [c]
      simp
    rw [hev, ← Category.assoc (v ▷ _), MonoidalCategory.associator_inv_naturality_left]
    rw [Category.assoc, ← Category.assoc ((v ▷ K₂) ▷ _), ← MonoidalCategory.comp_whiskerRight]
    have hbr : v ▷ K₂ ≫ (β_ K₁' K₂).hom = (β_ K₁ K₂).hom ≫ K₂ ◁ v :=
      BraidedCategory.braiding_naturality_left v K₂
    rw [hbr, MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← Category.assoc ((K₂ ◁ v) ▷ _), MonoidalCategory.associator_naturality_middle]
    simp only [Category.assoc]
  let pv : ((ihom K₁').obj ((ihom K₂).obj X)) ⟶ ((ihom K₁).obj ((ihom K₂).obj X)) :=
    (MonoidalClosed.pre v).app ((ihom K₂).obj X)
  have hRHS :
      K₁ ◁ (K₂ ◁ pv) ≫
        (α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
          (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
          (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
          (ihom.ev K₂).app X =
      (α_ K₁ K₂ ((ihom K₁').obj ((ihom K₂).obj X))).inv ≫
        (β_ K₁ K₂).hom ▷ ((ihom K₁').obj ((ihom K₂).obj X)) ≫
        (α_ K₂ K₁ ((ihom K₁').obj ((ihom K₂).obj X))).hom ≫
        K₂ ◁ (v ▷ ((ihom K₁').obj ((ihom K₂).obj X))) ≫
        K₂ ◁ (ihom.ev K₁').app ((ihom K₂).obj X) ≫
        (ihom.ev K₂).app X := by
    rw [← Category.assoc (K₁ ◁ _), MonoidalCategory.associator_inv_naturality_right K₁ K₂ pv]
    rw [Category.assoc, ← Category.assoc ((K₁ ⊗ K₂) ◁ pv),
      MonoidalCategory.whisker_exchange (β_ K₁ K₂).hom pv, Category.assoc]
    rw [← Category.assoc ((K₂ ⊗ K₁) ◁ pv), MonoidalCategory.associator_naturality_right K₂ K₁ pv]
    rw [Category.assoc, ← Category.assoc (K₂ ◁ _), ← MonoidalCategory.whiskerLeft_comp]
    have hpre : K₁ ◁ pv ≫ (ihom.ev K₁).app ((ihom K₂).obj X) =
        v ▷ ((ihom K₁').obj ((ihom K₂).obj X)) ≫ (ihom.ev K₁').app ((ihom K₂).obj X) := by
      dsimp only [pv]; simp
    rw [hpre, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  exact hLHS.trans hRHS.symm

/-- **Strict currying/swap identification for iterated arrow base-change**:
for any `K : SSet.{u}`, `v : Δ[0] ⟶ Δ[1]` (`[Mono v]`), and `ell : A ⟶ L`,
`arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)` is strictly isomorphic to
`functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)`. -/
structure ArrowVertexBaseChangePostcompIso
    (K : SSet.{u}) (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) where
  domIso :
    ((ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj A.obj)) ≅
      ((ihom K).obj ((ihom (Δ[1] : SSet.{u})).obj A.obj))
  codIso :
    (arrowVertexBaseChangeQCat v (functorQCatPostcomp K ell)).obj ≅
      ((ihom K).obj (arrowVertexBaseChangeQCat v ell).obj)
  comm :
    (arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)).hom ≫ codIso.hom =
      domIso.hom ≫ (functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)).hom

/-- Construction of `ArrowVertexBaseChangePostcompIso` using `ihomSwapIso` and right-adjoint
preservation of pullbacks by `(ihom K).obj`. -/
def arrowVertexBaseChangePostcompIso
    (K : SSet.{u}) (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    ArrowVertexBaseChangePostcompIso K v ell := by
  let r0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
    (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL : ((ihom (Δ[1] : SSet.{u})).obj L.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
    internalHomPrecomp v L.obj
  let r0K : ((ihom (Δ[0] : SSet.{u})).obj ((ihom K).obj A.obj)) ⟶
      ((ihom (Δ[0] : SSet.{u})).obj ((ihom K).obj L.obj)) :=
    (ihom (Δ[0] : SSet.{u})).map ((ihom K).map ell.hom) ≫
      internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) ((ihom K).obj L.obj)
  let pLK : ((ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj L.obj)) ⟶
      ((ihom (Δ[0] : SSet.{u})).obj ((ihom K).obj L.obj)) :=
    internalHomPrecomp v ((ihom K).obj L.obj)
  have hr0_eq : r0 = (ihom (Δ[0] : SSet.{u})).map ell.hom := by
    dsimp only [r0]; rw [internalHomPrecomp_id_local, Category.comp_id]
  have hr0K_eq : r0K = (ihom (Δ[0] : SSet.{u})).map ((ihom K).map ell.hom) := by
    dsimp only [r0K]; rw [internalHomPrecomp_id_local, Category.comp_id]
  let eA0 := ihomSwapIso (Δ[0] : SSet.{u}) K A.obj
  let eL0 := ihomSwapIso (Δ[0] : SSet.{u}) K L.obj
  let eA1 := ihomSwapIso (Δ[1] : SSet.{u}) K A.obj
  let eL1 := ihomSwapIso (Δ[1] : SSet.{u}) K L.obj
  let cK : PullbackCone ((ihom K).map r0) ((ihom K).map pL) :=
    PullbackCone.mk
      ((ihom K).map (pullback.fst r0 pL))
      ((ihom K).map (pullback.snd r0 pL))
      (by rw [← Functor.map_comp, pullback.condition, Functor.map_comp])
  have hpbK : IsLimit cK :=
    isLimitPullbackConeMapOfIsLimit (ihom K) _ (pullbackIsPullback r0 pL)
  have hsq_r0 : eA0.hom ≫ (ihom K).map r0 = r0K ≫ eL0.hom := by
    rw [hr0_eq, hr0K_eq]
    exact ihomSwapIso_hom_naturality_obj (Δ[0] : SSet.{u}) K ell.hom
  have hsq_pL : eL1.hom ≫ (ihom K).map pL = pLK ≫ eL0.hom :=
    ihomSwapIso_hom_naturality_fst v K L.obj
  have hsq_r0_inv : (ihom K).map r0 ≫ eL0.inv = eA0.inv ≫ r0K := by
    calc
      (ihom K).map r0 ≫ eL0.inv
          = (eA0.inv ≫ eA0.hom) ≫ (ihom K).map r0 ≫ eL0.inv := by
            rw [eA0.inv_hom_id, Category.id_comp]
      _ = eA0.inv ≫ (eA0.hom ≫ (ihom K).map r0) ≫ eL0.inv := by simp only [Category.assoc]
      _ = eA0.inv ≫ (r0K ≫ eL0.hom) ≫ eL0.inv := by rw [hsq_r0]
      _ = eA0.inv ≫ r0K := by rw [Category.assoc, eL0.hom_inv_id, Category.comp_id]
  have hsq_pL_inv : (ihom K).map pL ≫ eL0.inv = eL1.inv ≫ pLK := by
    calc
      (ihom K).map pL ≫ eL0.inv
          = (eL1.inv ≫ eL1.hom) ≫ (ihom K).map pL ≫ eL0.inv := by
            rw [eL1.inv_hom_id, Category.id_comp]
      _ = eL1.inv ≫ (eL1.hom ≫ (ihom K).map pL) ≫ eL0.inv := by simp only [Category.assoc]
      _ = eL1.inv ≫ (pLK ≫ eL0.hom) ≫ eL0.inv := by rw [hsq_pL]
      _ = eL1.inv ≫ pLK := by rw [Category.assoc, eL0.hom_inv_id, Category.comp_id]
  let codHom : pullback r0K pLK ⟶ ((ihom K).obj (pullback r0 pL)) :=
    hpbK.lift (PullbackCone.mk
      (pullback.fst r0K pLK ≫ eA0.hom)
      (pullback.snd r0K pLK ≫ eL1.hom)
      (by
        calc
          (pullback.fst r0K pLK ≫ eA0.hom) ≫ (ihom K).map r0
              = pullback.fst r0K pLK ≫ eA0.hom ≫ (ihom K).map r0 := Category.assoc _ _ _
          _ = pullback.fst r0K pLK ≫ r0K ≫ eL0.hom := by rw [hsq_r0]
          _ = (pullback.fst r0K pLK ≫ r0K) ≫ eL0.hom := (Category.assoc _ _ _).symm
          _ = (pullback.snd r0K pLK ≫ pLK) ≫ eL0.hom := by rw [pullback.condition]
          _ = pullback.snd r0K pLK ≫ pLK ≫ eL0.hom := Category.assoc _ _ _
          _ = pullback.snd r0K pLK ≫ eL1.hom ≫ (ihom K).map pL := by rw [← hsq_pL]
          _ = (pullback.snd r0K pLK ≫ eL1.hom) ≫ (ihom K).map pL := (Category.assoc _ _ _).symm))
  let codInv : ((ihom K).obj (pullback r0 pL)) ⟶ pullback r0K pLK :=
    pullback.lift
      ((ihom K).map (pullback.fst r0 pL) ≫ eA0.inv)
      ((ihom K).map (pullback.snd r0 pL) ≫ eL1.inv)
      (by
        rw [Category.assoc, ← hsq_r0_inv, Category.assoc, ← hsq_pL_inv,
          ← Category.assoc, ← Category.assoc, ← Functor.map_comp, pullback.condition,
          Functor.map_comp])
  have hcodHom_fst : codHom ≫ (ihom K).map (pullback.fst r0 pL) =
      pullback.fst r0K pLK ≫ eA0.hom :=
    hpbK.fac _ WalkingCospan.left
  have hcodHom_snd : codHom ≫ (ihom K).map (pullback.snd r0 pL) =
      pullback.snd r0K pLK ≫ eL1.hom :=
    hpbK.fac _ WalkingCospan.right
  let codIso :
      (arrowVertexBaseChangeQCat v (functorQCatPostcomp K ell)).obj ≅
        ((ihom K).obj (arrowVertexBaseChangeQCat v ell).obj) :=
    { hom := codHom
      inv := codInv
      hom_inv_id := by
        apply pullback.hom_ext
        · calc
            (codHom ≫ codInv) ≫ pullback.fst r0K pLK
                = codHom ≫ codInv ≫ pullback.fst r0K pLK := Category.assoc _ _ _
            _ = codHom ≫ (ihom K).map (pullback.fst r0 pL) ≫ eA0.inv := by
                  rw [pullback.lift_fst]
            _ = (codHom ≫ (ihom K).map (pullback.fst r0 pL)) ≫ eA0.inv := by
                  rw [← Category.assoc]
            _ = (pullback.fst r0K pLK ≫ eA0.hom) ≫ eA0.inv := by rw [hcodHom_fst]
            _ = 𝟙 _ ≫ pullback.fst r0K pLK := by
                  rw [Category.assoc, eA0.hom_inv_id, Category.comp_id, Category.id_comp]
        · calc
            (codHom ≫ codInv) ≫ pullback.snd r0K pLK
                = codHom ≫ codInv ≫ pullback.snd r0K pLK := Category.assoc _ _ _
            _ = codHom ≫ (ihom K).map (pullback.snd r0 pL) ≫ eL1.inv := by
                  rw [pullback.lift_snd]
            _ = (codHom ≫ (ihom K).map (pullback.snd r0 pL)) ≫ eL1.inv := by
                  rw [← Category.assoc]
            _ = (pullback.snd r0K pLK ≫ eL1.hom) ≫ eL1.inv := by rw [hcodHom_snd]
            _ = 𝟙 _ ≫ pullback.snd r0K pLK := by
                  rw [Category.assoc, eL1.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply PullbackCone.IsLimit.hom_ext hpbK
        · change (codInv ≫ codHom) ≫ (ihom K).map (pullback.fst r0 pL) =
            𝟙 _ ≫ (ihom K).map (pullback.fst r0 pL)
          rw [Category.assoc, hcodHom_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, eA0.inv_hom_id, Category.comp_id, Category.id_comp]
        · change (codInv ≫ codHom) ≫ (ihom K).map (pullback.snd r0 pL) =
            𝟙 _ ≫ (ihom K).map (pullback.snd r0 pL)
          rw [Category.assoc, hcodHom_snd, ← Category.assoc, pullback.lift_snd,
            Category.assoc, eL1.inv_hom_id, Category.comp_id, Category.id_comp] }
  refine ⟨eA1, codIso, ?_⟩
  let fK : ((ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj A.obj)) ⟶ pullback r0K pLK :=
    (arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)).hom
  let fA : ((ihom (Δ[1] : SSet.{u})).obj A.obj) ⟶ pullback r0 pL :=
    (arrowVertexBaseChangeFirstMap v ell).hom
  apply PullbackCone.IsLimit.hom_ext hpbK
  · change (fK ≫ codHom) ≫ (ihom K).map (pullback.fst r0 pL) =
      (eA1.hom ≫ (ihom K).map fA) ≫ (ihom K).map (pullback.fst r0 pL)
    rw [Category.assoc, hcodHom_fst, ← Category.assoc,
      show fK ≫ pullback.fst r0K pLK = internalHomPrecomp v ((ihom K).obj A.obj) from
        pullback.lift_fst _ _ _,
      Category.assoc, ← Functor.map_comp,
      show fA ≫ pullback.fst r0 pL = internalHomPrecomp v A.obj from
        pullback.lift_fst _ _ _]
    exact (ihomSwapIso_hom_naturality_fst v K A.obj).symm
  · change (fK ≫ codHom) ≫ (ihom K).map (pullback.snd r0 pL) =
      (eA1.hom ≫ (ihom K).map fA) ≫ (ihom K).map (pullback.snd r0 pL)
    rw [Category.assoc, hcodHom_snd, ← Category.assoc,
      show fK ≫ pullback.snd r0K pLK =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) ((ihom K).obj A.obj) ≫
            (ihom (Δ[1] : SSet.{u})).map ((ihom K).map ell.hom) from
          pullback.lift_snd _ _ _,
      Category.assoc, Category.assoc, ← Functor.map_comp,
      show fA ≫ pullback.snd r0 pL =
        internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom from
          pullback.lift_snd _ _ _,
      internalHomPrecomp_id_local, internalHomPrecomp_id_local, Category.id_comp, Category.id_comp]
    exact (ihomSwapIso_hom_naturality_obj (Δ[1] : SSet.{u}) K ell.hom).symm

/-- **Vertical-localization reduction for `hIterFirst`**:
reduces `IsWLocalizationEquivalence` for
`arrowVertexBaseChangeFirstMap (δ 1) (functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap)`
to vertical-source localization on the iterated arrow category plus iterated base-change
marking reflection. -/
theorem directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_verticalLocalization_and_reflection
    (hIterVert : MappingQuasicategoryLocalizationProperty
      (arrowVerticalEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)))
    (hIterReflect : ∀ (Q : SSet.QCat.{1})
      (F : (arrowVertexBaseChangeQCat
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).obj ⟶ Q.obj),
      InvertsMarkedEdges
        (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
        ((arrowVertexBaseChangeFirstMap
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom ≫ F) →
      InvertsMarkedEdges
        (arrowVertexBaseChangeEdgeMarking
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
          directDGArrowQCatEdgeMarking
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) F) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges)) :=
  isWLocalizationEquivalence_arrowVertexBaseChangeFirstMap_of_verticalLocalization
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
      directDGQCat_invertsMarkedEdges)
    hIterVert hIterReflect

/-- **Unconditional `hhorn`-free direct-DG `SquareShape` localization** from arrow localization
and `hIterFirst`: discharges the iterated second-stage localization `hSecond` directly from
`hArrow` and Section 1's unconditional `cornerFirstStage_internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence`
applied to `Fun(Δ[1], directDGEquivalenceForcingQCat)`. -/
theorem directDG_mappingLocalization_squareShape_of_arrow_and_iteratedSourceFirstMap_noHorn
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hIterFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (IsPushout.id_horiz
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
        (A := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat))
        (L := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
          (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat))
        (W := directDGArrowQCatEdgeMarking)
        (ell := functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges (Δ[1] : SSet.{1})
          directDGQCat_invertsMarkedEdges))) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) := by
  let A₁ := functorQCat (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGHomotopyCoherentNerveQCat)
  let L₁ := functorQCat (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat
    (canonicalFunctorQuasicategory (Δ[1] : SSet.{1}) directDGEquivalenceForcingQCat)
  let ell₁ : A₁ ⟶ L₁ :=
    functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap
  have hArrow' : MappingQuasicategoryLocalizationProperty directDGArrowQCatEdgeMarking ell₁ := by
    dsimp only [directDGArrowQCatEdgeMarking, directDGQCatEdgeMarking]
    exact hArrow
  have hLoc0 : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[0] : SSet.{1}) directDGArrowQCatEdgeMarking)
      (functorQCatPostcomp (Δ[0] : SSet.{1}) ell₁) :=
    mappingLocalization_functorQCatPostcomp_stdSimplexZero hArrow'
  have hSecond : MappingQuasicategoryLocalizationProperty
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking ell₁)
      (arrowVertexBaseChangeSecondMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})) ell₁) :=
    pushoutBaseChangeSecondMap_mappingLocalization_of_simplex_horn
      (IsPushout.id_horiz
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1})))
      directDGArrowQCatEdgeMarking ell₁ hLoc0
      (cornerFirstStage_internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence L₁)
  exact directDG_mappingLocalization_functorQCatPostcomp_squareShape_of_vertexBaseChange
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    hIterFirst hSecond

end IteratedArrowFirstStage

/-! ## Section 4: Corner Base-Change Marking Reflection (`hReflectPb` & `hReflectPo`) -/

section CornerBaseChangeMarkingReflection

private lemma edgeIsEquivalence_d0_of_d2_d1_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (h2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)))
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) := by
  have hd01 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd00 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ) :=
    congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))
  let e2 := SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)
  let e0 := SSet.Edge.mk (Q.δ (0 : Fin 3) σ) hd01 rfl
  let e1 := SSet.Edge.mk (Q.δ (1 : Fin 3) σ) hd11 hd00
  have hcomp : SSet.Edge.CompStruct e2 e0 e1 := ⟨σ, rfl, rfl, rfl⟩
  have h1' : EdgeIsEquivalence e1 := edgeIsEquivalence_of_edge_eq_local h1 rfl
  have h0' : EdgeIsEquivalence e0 := by
    unfold EdgeIsEquivalence at h2 h1' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    exact IsIso.of_isIso_fac_left hcomp_eq
  exact edgeIsEquivalence_of_edge_eq_local h0' rfl

private lemma edgeIsEquivalence_d2_of_d1_d0_local {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)))
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ))) :
    EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)) := by
  have hd01 : Q.δ (1 : Fin 2) (Q.δ (0 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd11 : Q.δ (1 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (1 : Fin 2) (Q.δ (2 : Fin 3) σ) :=
    (congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))).symm
  have hd00 : Q.δ (0 : Fin 2) (Q.δ (1 : Fin 3) σ) = Q.δ (0 : Fin 2) (Q.δ (0 : Fin 3) σ) :=
    congrArg (fun f ↦ f σ) (Q.δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))
  let e2 := SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)
  let e0 := SSet.Edge.mk (Q.δ (0 : Fin 3) σ) hd01 rfl
  let e1 := SSet.Edge.mk (Q.δ (1 : Fin 3) σ) hd11 hd00
  have hcomp : SSet.Edge.CompStruct e2 e0 e1 := ⟨σ, rfl, rfl, rfl⟩
  have h0' : EdgeIsEquivalence e0 := edgeIsEquivalence_of_edge_eq_local h0 rfl
  have h1' : EdgeIsEquivalence e1 := edgeIsEquivalence_of_edge_eq_local h1 rfl
  have h2' : EdgeIsEquivalence e2 := by
    unfold EdgeIsEquivalence at h0' h1' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    exact IsIso.of_isIso_fac_right hcomp_eq
  exact edgeIsEquivalence_of_edge_eq_local h2' rfl

private lemma edgeIsEquivalence_pullback_fst_functorRestriction
    {X : SSet.QCat.{u}} {A : SSet.QCat.{u}} {K₀ K₁ : SSet.{u}}
    (v : K₀ ⟶ K₁) [Mono v]
    (q : X.obj ⟶ (ihom K₀).obj A.obj)
    [SSet.Quasicategory (pullback (internalHomPrecomp v A.obj) q)]
    (e : (pullback (internalHomPrecomp v A.obj) q) _⦋1⦌)
    (h1 : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.fst (internalHomPrecomp v A.obj) q).app (op ⦋1⦌) e)))
    (h2 : EdgeIsEquivalence (SSet.Edge.mk'
      ((pullback.snd (internalHomPrecomp v A.obj) q).app (op ⦋1⦌) e))) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  let pA := internalHomPrecomp v A.obj
  have _ : SSet.Quasicategory X.obj := X.property
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory ((ihom K₁).obj A.obj) := quasicategory_ihom
  have _ : SSet.InnerFibration (pullback.fst q pA) :=
    (qcatIsofibration_pullback_fst q pA (qcatIsofibration_functorQCatRestriction v A)).innerFibration
  have _ : SSet.Quasicategory (pullback q pA) :=
    SSet.quasicategory_of_innerFibration (pullback.fst q pA)
  let sw : pullback pA q ≅ pullback q pA :=
    { hom := pullback.lift (pullback.snd pA q) (pullback.fst pA q) pullback.condition.symm
      inv := pullback.lift (pullback.snd q pA) (pullback.fst q pA) pullback.condition.symm
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp] }
  have hsw : EdgeIsEquivalence (SSet.Edge.mk' (sw.hom.app (op ⦋1⦌) e)) := by
    apply edgeIsEquivalence_pullback_functorRestriction (X := X) (L := A) v q
    · have hc : sw.hom ≫ pullback.fst q pA = pullback.snd pA q := pullback.lift_fst _ _ _
      exact edgeIsEquivalence_of_edge_eq_local h2 (sset_hom_eq_apply hc (op ⦋1⦌) e).symm
    · have hc : sw.hom ≫ pullback.snd q pA = pullback.fst pA q := pullback.lift_snd _ _ _
      exact edgeIsEquivalence_of_edge_eq_local h1 (sset_hom_eq_apply hc (op ⦋1⦌) e).symm
  exact edgeIsEquivalence_of_edge_eq_local (hsw.map sw.inv)
    (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge]
        exact sset_iso_hom_inv_apply sw (op ⦋1⦌) e)

private lemma sset_hom_sigma_apply {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (i : Fin (n + 1)) (x : X _⦋n⦌) :
    f.app (op ⦋n + 1⦌) (X.σ i x) = Y.σ i (f.app (op ⦋n⦌) x) :=
  sset_hom_map_apply f (SimplexCategory.σ i).op x

private lemma internalHomPrecomp_preservesPointwiseMarking_local
    {K₁ K₂ : SSet.{u}} (u : K₁ ⟶ K₂) {A : SSet.{u}} (W : EdgeMarking A)
    (e : ((ihom K₂).obj A) _⦋1⦌) (he : (pointwiseEdgeMarking K₂ W).marked e) :
    (pointwiseEdgeMarking K₁ W).marked ((internalHomPrecomp u A).app (op ⦋1⦌) e) := by
  intro x
  have hcomp := internalHomPrecomp_comp_evaluationAtVertex (Q := A) u x
  change W.marked ((internalHomPrecomp u A ≫ internalHomEvaluationAtVertex K₁ A x).app (op ⦋1⦌) e)
  rw [hcomp]
  exact he (u.app (op ⦋0⦌) x)

/-- Right-roof 2-simplex factorization property for `arrowVertexBaseChangeFirstMap v ell`:
every `arrowVertexBaseChangeEdgeMarking v W ell`-marked edge `e_B` (over `e0` in `Fun(Δ[0], A)`)
is connected by a pair of 2-simplices `(P_B, α_B)` over `(σ₁ e0, σ₀ e0)` to the image of a
pointwise `W`-marked edge `sqA` in `Fun(Δ[1], A)`. -/
def ArrowVertexBaseChangeRightEdgeFactorization
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) : Prop :=
  ∀ e_B : (arrowVertexBaseChangeQCat v ell).obj _⦋1⦌,
    (arrowVertexBaseChangeEdgeMarking v W ell).marked e_B →
    let r₁ : (ihom (Δ[0] : SSet.{u})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj :=
      (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL := internalHomPrecomp v L.obj
    let e0 := (pullback.fst r₁ pL).app (op ⦋1⦌) e_B
    ∃ (sqA : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌)
      (P_B α_B : (arrowVertexBaseChangeQCat v ell).obj _⦋2⦌),
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked sqA ∧
      (pullback.fst r₁ pL).app (op ⦋2⦌) P_B =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e0 ∧
      (arrowVertexBaseChangeQCat v ell).obj.δ (2 : Fin 3) P_B =
        (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) sqA ∧
      EdgeIsEquivalence (SSet.Edge.mk' ((arrowVertexBaseChangeQCat v ell).obj.δ (0 : Fin 3) P_B)) ∧
      (pullback.fst r₁ pL).app (op ⦋2⦌) α_B =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e0 ∧
      EdgeIsEquivalence (SSet.Edge.mk' ((arrowVertexBaseChangeQCat v ell).obj.δ (2 : Fin 3) α_B)) ∧
      (arrowVertexBaseChangeQCat v ell).obj.δ (1 : Fin 3) α_B =
        (arrowVertexBaseChangeQCat v ell).obj.δ (1 : Fin 3) P_B ∧
      (arrowVertexBaseChangeQCat v ell).obj.δ (0 : Fin 3) α_B = e_B

/-- Left-roof 2-simplex factorization property (dual to `ArrowVertexBaseChangeRightEdgeFactorization`)
for `arrowVertexBaseChangeFirstMap v ell`: every marked edge `e_B` (over `e0`) is connected by
`(P_B, α_B)` over `(σ₀ e0, σ₁ e0)` to the image of a pointwise `W`-marked edge `sqA`. -/
def ArrowVertexBaseChangeLeftEdgeFactorization
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L) : Prop :=
  ∀ e_B : (arrowVertexBaseChangeQCat v ell).obj _⦋1⦌,
    (arrowVertexBaseChangeEdgeMarking v W ell).marked e_B →
    let r₁ : (ihom (Δ[0] : SSet.{u})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj :=
      (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL := internalHomPrecomp v L.obj
    let e0 := (pullback.fst r₁ pL).app (op ⦋1⦌) e_B
    ∃ (sqA : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌)
      (P_B α_B : (arrowVertexBaseChangeQCat v ell).obj _⦋2⦌),
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked sqA ∧
      (pullback.fst r₁ pL).app (op ⦋2⦌) P_B =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e0 ∧
      EdgeIsEquivalence (SSet.Edge.mk' ((arrowVertexBaseChangeQCat v ell).obj.δ (2 : Fin 3) P_B)) ∧
      (arrowVertexBaseChangeQCat v ell).obj.δ (0 : Fin 3) P_B =
        (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) sqA ∧
      (pullback.fst r₁ pL).app (op ⦋2⦌) α_B =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e0 ∧
      (arrowVertexBaseChangeQCat v ell).obj.δ (2 : Fin 3) α_B = e_B ∧
      (arrowVertexBaseChangeQCat v ell).obj.δ (1 : Fin 3) α_B =
        (arrowVertexBaseChangeQCat v ell).obj.δ (1 : Fin 3) P_B ∧
      EdgeIsEquivalence (SSet.Edge.mk' ((arrowVertexBaseChangeQCat v ell).obj.δ (0 : Fin 3) α_B))

/-- **General corner marking reflection from right-roof base-change edge factorization**:
discharges `hReflect` for `pushoutBaseChangeFirstMap hpo ell` (e.g. `PullbackCornerShape`)
by pairing `(σ₁ e₁, P_B)` and `(σ₀ e₁, α_B)` in `Fun(Δ[1], A) ×_{Fun(Δ[0], A)} B`. -/
theorem pushoutBaseChangeFirstMap_reflectsMarking_of_rightEdgeFactorization
    {K : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})} [Mono v]
    {i' g' : (Δ[1] : SSet.{u}) ⟶ K} (hpo : IsPushout v v i' g')
    (hVertSurj : ∀ k : K _⦋0⦌,
      (∃ a : (Δ[1] : SSet.{u}) _⦋0⦌, i'.app (op ⦋0⦌) a = k) ∨
      (∃ b : (Δ[1] : SSet.{u}) _⦋0⦌, g'.app (op ⦋0⦌) b = k))
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hFac : ArrowVertexBaseChangeRightEdgeFactorization v W ell)
    (Q : SSet.QCat.{u})
    (F : (pushoutBaseChangeQCat v v ell).obj ⟶ Q.obj)
    (hF : InvertsMarkedEdges (pointwiseEdgeMarking K W)
      ((pushoutBaseChangeFirstMap hpo ell).hom ≫ F)) :
    InvertsMarkedEdges (pushoutBaseChangeEdgeMarking v v W ell) F := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  let isoData := cornerFirstMapPullbackIso hpo ell
  let pA := internalHomPrecomp v A.obj
  let r₁ : (ihom (Δ[0] : SSet.{u})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj :=
    (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp v L.obj
  let B := arrowVertexBaseChangeQCat v ell
  let q : B.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj := pullback.fst r₁ pL
  let φ := arrowVertexBaseChangeFirstMap v ell
  have _ : SSet.Quasicategory B.obj := B.property
  have _ : SSet.InnerFibration (pullback.snd pA q) :=
    (qcatIsofibration_pullback_snd pA q (qcatIsofibration_functorQCatRestriction v A)).innerFibration
  have _ : SSet.Quasicategory (pullback pA q) :=
    SSet.quasicategory_of_innerFibration (pullback.snd pA q)
  let codIsoHom : (pushoutBaseChangeQCat v v ell).obj ⟶ pullback pA q := isoData.codIso.hom
  let codIsoInv : pullback pA q ⟶ (pushoutBaseChangeQCat v v ell).obj := isoData.codIso.inv
  let F' : pullback pA q ⟶ Q.obj := codIsoInv ≫ F
  intro e he
  let e_pb : (pullback pA q) _⦋1⦌ := codIsoHom.app (op ⦋1⦌) e
  let e₁ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := (pullback.fst pA q).app (op ⦋1⦌) e_pb
  let e_B : B.obj _⦋1⦌ := (pullback.snd pA q).app (op ⦋1⦌) e_pb
  let e0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌ := q.app (op ⦋1⦌) e_B
  have hpA_e1 : pA.app (op ⦋1⦌) e₁ = e0 :=
    sset_hom_eq_apply (pullback.condition (f := pA) (g := q)) (op ⦋1⦌) e_pb
  have he₁ : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e₁ := by
    have hc : codIsoHom ≫ pullback.fst pA q =
        pullback.fst ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL :=
      pullback.lift_fst _ _ _
    have h1 : e₁ = (pullback.fst ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL).app (op ⦋1⦌) e :=
      sset_hom_eq_apply hc (op ⦋1⦌) e
    rw [h1]
    exact he.1
  have he_B : (arrowVertexBaseChangeEdgeMarking v W ell).marked e_B := by
    constructor
    · change (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W).marked e0
      rw [← hpA_e1]
      exact internalHomPrecomp_preservesPointwiseMarking_local v W e₁ he₁
    · have hc : (codIsoHom ≫ pullback.snd pA q) ≫ pullback.snd r₁ pL =
          pullback.snd ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL := by
        have hs : codIsoHom ≫ pullback.snd pA q =
            pullback.lift
              (pullback.fst ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL ≫ pA)
              (pullback.snd ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL)
              (by
                dsimp only [r₁, pA, pL]
                rw [Category.assoc, ← Category.assoc (internalHomPrecomp v A.obj),
                  show internalHomPrecomp v A.obj ≫ (ihom (Δ[0] : SSet.{u})).map ell.hom =
                      (ihom (Δ[1] : SSet.{u})).map ell.hom ≫ internalHomPrecomp v L.obj by
                    dsimp only [internalHomPrecomp]
                    exact ((MonoidalClosed.pre v).naturality ell.hom).symm,
                  Category.assoc,
                  show internalHomPrecomp v L.obj ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj =
                      internalHomPrecomp v L.obj by
                    rw [internalHomPrecomp_comp_local, Category.id_comp]]
                exact pullback.condition) :=
          pullback.lift_snd _ _ _
        exact (congrArg (· ≫ pullback.snd r₁ pL) hs).trans (pullback.lift_snd _ _ _)
      have h_eq : (pullback.snd ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL).app (op ⦋1⦌) e =
          (pullback.snd r₁ pL).app (op ⦋1⦌) e_B :=
        (sset_hom_eq_apply hc (op ⦋1⦌) e).symm
      exact edgeIsEquivalence_of_edge_eq_local he.2 h_eq
  obtain ⟨sqA, P_B, α_B, hsqA, hPB_fst, hPB_d2, hPB_d0_eq, hαB_fst, hαB_d2_eq, hαB_d1, hαB_d0⟩ :=
    hFac e_B he_B
  -- Build `S₁ = (σ₁ e₁, P_B)` and `S₀ = (σ₀ e₁, α_B)` in `pullback pA q`.
  have hmatch₁ :
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁) ≫ pA =
        SSet.yonedaEquiv.symm P_B ≫ q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, sset_hom_sigma_apply pA (1 : Fin 2) e₁,
      hpA_e1]
    exact hPB_fst.symm
  have hmatch₀ :
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₁) ≫ pA =
        SSet.yonedaEquiv.symm α_B ≫ q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, sset_hom_sigma_apply pA (0 : Fin 2) e₁,
      hpA_e1]
    exact hαB_fst.symm
  let S₁ : (pullback pA q) _⦋2⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁))
      (SSet.yonedaEquiv.symm P_B) hmatch₁)
  let S₀ : (pullback pA q) _⦋2⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₁))
      (SSet.yonedaEquiv.symm α_B) hmatch₀)
  have hS₁_fst : (pullback.fst pA q).app (op ⦋2⦌) S₁ =
      ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁ := by
    change (pullback.fst pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hS₁_snd : (pullback.snd pA q).app (op ⦋2⦌) S₁ = P_B := by
    change (pullback.snd pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hS₀_fst : (pullback.fst pA q).app (op ⦋2⦌) S₀ =
      ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₁ := by
    change (pullback.fst pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hS₀_snd : (pullback.snd pA q).app (op ⦋2⦌) S₀ = α_B := by
    change (pullback.snd pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  -- `d₂(S₁)` is in the image of a pointwise `W`-marked edge `e_K` in `Fun(K, A)`.
  have hpA_sqA : pA.app (op ⦋1⦌) sqA = e0 := by
    have hphi_fst : φ.hom ≫ q = pA := pullback.lift_fst _ _ _
    have h1 := (sset_hom_eq_apply hphi_fst (op ⦋1⦌) sqA).symm
    change pA.app (op ⦋1⦌) sqA = q.app (op ⦋1⦌) (φ.hom.app (op ⦋1⦌) sqA) at h1
    rw [h1, ← hPB_d2, sset_hom_delta_apply q (2 : Fin 3) P_B]
    change ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (2 : Fin 3) ((pullback.fst r₁ pL).app (op ⦋2⦌) P_B) = e0
    rw [hPB_fst]
    exact ConcreteCategory.congr_hom
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e0
  have heK_match : SSet.yonedaEquiv.symm e₁ ≫ pA = SSet.yonedaEquiv.symm sqA ≫ pA := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hpA_e1, hpA_sqA]
  let eK_pb : (pullback pA pA) _⦋1⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e₁) (SSet.yonedaEquiv.symm sqA) heK_match)
  let e_K : ((ihom K).obj A.obj) _⦋1⦌ := isoData.domIso.inv.app (op ⦋1⦌) eK_pb
  have heK_marked : (pointwiseEdgeMarking K W).marked e_K := by
    intro k
    rcases hVertSurj k with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hcomp := internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) i' a
      have h1 := sset_hom_eq_apply hcomp.symm (op ⦋1⦌) e_K
      rw [h1]
      change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj a).app (op ⦋1⦌)
        ((internalHomPrecomp i' A.obj).app (op ⦋1⦌) e_K))
      have hi' : (internalHomPrecomp i' A.obj).app (op ⦋1⦌) e_K = e₁ := by
        have hc : isoData.domIso.inv ≫ internalHomPrecomp i' A.obj = pullback.fst pA pA :=
          (ihom_isPullback_of_isPushout hpo A.obj).lift_fst _ _ _
        have h2 := sset_hom_eq_apply hc (op ⦋1⦌) eK_pb
        change (internalHomPrecomp i' A.obj).app (op ⦋1⦌) e_K =
          (pullback.fst pA pA).app (op ⦋1⦌) eK_pb at h2
        rw [h2]
        change (pullback.fst pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _) = e₁
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      rw [hi']
      exact he₁ a
    · have hcomp := internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) g' b
      have h1 := sset_hom_eq_apply hcomp.symm (op ⦋1⦌) e_K
      rw [h1]
      change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj b).app (op ⦋1⦌)
        ((internalHomPrecomp g' A.obj).app (op ⦋1⦌) e_K))
      have hg' : (internalHomPrecomp g' A.obj).app (op ⦋1⦌) e_K = sqA := by
        have hc : isoData.domIso.inv ≫ internalHomPrecomp g' A.obj = pullback.snd pA pA :=
          (ihom_isPullback_of_isPushout hpo A.obj).lift_snd _ _ _
        have h2 := sset_hom_eq_apply hc (op ⦋1⦌) eK_pb
        change (internalHomPrecomp g' A.obj).app (op ⦋1⦌) e_K =
          (pullback.snd pA pA).app (op ⦋1⦌) eK_pb at h2
        rw [h2]
        change (pullback.snd pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _) = sqA
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
      rw [hg']
      exact hsqA b
  have hS₁_d2 : (pullback pA q).δ (2 : Fin 3) S₁ =
      (codIsoHom.app (op ⦋1⦌)) ((pushoutBaseChangeFirstMap hpo ell).hom.app (op ⦋1⦌) e_K) := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₁) = _
      rw [sset_hom_delta_apply (pullback.fst pA q) (2 : Fin 3) S₁, hS₁_fst]
      have hL : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (2 : Fin 3)
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁) = e₁ :=
        ConcreteCategory.congr_hom
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e₁
      rw [hL]
      have hR : ((pushoutBaseChangeFirstMap hpo ell).hom ≫ codIsoHom) ≫ pullback.fst pA q =
          isoData.domIso.hom ≫ pullback.fst pA pA := by
        exact (congrArg (· ≫ pullback.fst pA q) isoData.comm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (isoData.domIso.hom ≫ ·) (pullback.lift_fst _ _ _)))
      have h2 := sset_hom_eq_apply hR (op ⦋1⦌) e_K
      refine Eq.trans ?_ h2.symm
      change e₁ = (pullback.fst pA pA).app (op ⦋1⦌) (isoData.domIso.hom.app (op ⦋1⦌) e_K)
      rw [sset_iso_inv_hom_apply isoData.domIso (op ⦋1⦌) eK_pb]
      change e₁ = (pullback.fst pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₁) = _
      rw [sset_hom_delta_apply (pullback.snd pA q) (2 : Fin 3) S₁, hS₁_snd, hPB_d2]
      have hR : ((pushoutBaseChangeFirstMap hpo ell).hom ≫ codIsoHom) ≫ pullback.snd pA q =
          isoData.domIso.hom ≫ pullback.snd pA pA ≫ φ.hom := by
        exact (congrArg (· ≫ pullback.snd pA q) isoData.comm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (isoData.domIso.hom ≫ ·) (pullback.lift_snd _ _ _)))
      have h2 := sset_hom_eq_apply hR (op ⦋1⦌) e_K
      refine Eq.trans ?_ h2.symm
      change φ.hom.app (op ⦋1⦌) sqA =
        φ.hom.app (op ⦋1⦌) ((pullback.snd pA pA).app (op ⦋1⦌) (isoData.domIso.hom.app (op ⦋1⦌) e_K))
      rw [sset_iso_inv_hom_apply isoData.domIso (op ⦋1⦌) eK_pb]
      congr 1
      change sqA = (pullback.snd pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hF'_S₁_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F'.app (op ⦋2⦌) S₁))) := by
    have heq : Q.obj.δ (2 : Fin 3) (F'.app (op ⦋2⦌) S₁) =
        ((pushoutBaseChangeFirstMap hpo ell).hom ≫ F).app (op ⦋1⦌) e_K := by
      rw [← sset_hom_delta_apply F' (2 : Fin 3) S₁, hS₁_d2]
      change F.app (op ⦋1⦌) (isoData.codIso.inv.app (op ⦋1⦌) (isoData.codIso.hom.app (op ⦋1⦌) _)) = _
      rw [sset_iso_hom_inv_apply isoData.codIso (op ⦋1⦌) _]
      rfl
    exact edgeIsEquivalence_of_edge_eq_local (hF e_K heK_marked) heq.symm
  have hS₁_d0_eq : EdgeIsEquivalence (SSet.Edge.mk' ((pullback pA q).δ (0 : Fin 3) S₁)) := by
    apply edgeIsEquivalence_pullback_fst_functorRestriction (X := B) (A := A) v q
    · have h1 : (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₁) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
            (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e₁) := by
        rw [sset_hom_delta_apply (pullback.fst pA q) (0 : Fin 3) S₁, hS₁_fst]
        exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_of_le
          (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e₁
      exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) h1.symm
    · have h2 : (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₁) =
          B.obj.δ (0 : Fin 3) P_B := by
        rw [sset_hom_delta_apply (pullback.snd pA q) (0 : Fin 3) S₁, hS₁_snd]
      exact edgeIsEquivalence_of_edge_eq_local hPB_d0_eq h2.symm
  have hF'_S₁_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F'.app (op ⦋2⦌) S₁))) :=
    edgeIsEquivalence_of_edge_eq_local (hS₁_d0_eq.map F')
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
            ← sset_hom_delta_apply F' (0 : Fin 3) S₁])
  have hF'_S₁_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F'.app (op ⦋2⦌) S₁))) :=
    edgeIsEquivalence_d1_of_d2_d0_local (F'.app (op ⦋2⦌) S₁) hF'_S₁_d2 hF'_S₁_d0
  -- Now 2-out-of-3 on `F'(S₀)` yields `EdgeIsEquivalence (F(e))`.
  have hS₀_d2_eq : EdgeIsEquivalence (SSet.Edge.mk' ((pullback pA q).δ (2 : Fin 3) S₀)) := by
    apply edgeIsEquivalence_pullback_fst_functorRestriction (X := B) (A := A) v q
    · have h1 : (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₀) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
            (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e₁) := by
        rw [sset_hom_delta_apply (pullback.fst pA q) (2 : Fin 3) S₀, hS₀_fst]
        exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_of_gt
          (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e₁
      exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) h1.symm
    · have h2 : (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₀) =
          B.obj.δ (2 : Fin 3) α_B := by
        rw [sset_hom_delta_apply (pullback.snd pA q) (2 : Fin 3) S₀, hS₀_snd]
      exact edgeIsEquivalence_of_edge_eq_local hαB_d2_eq h2.symm
  have hS₀_d1_eq_S₁_d1 : (pullback pA q).δ (1 : Fin 3) S₀ = (pullback pA q).δ (1 : Fin 3) S₁ := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₀) =
        (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₁)
      rw [sset_hom_delta_apply (pullback.fst pA q) (1 : Fin 3) S₀,
        sset_hom_delta_apply (pullback.fst pA q) (1 : Fin 3) S₁, hS₀_fst, hS₁_fst]
      exact (ConcreteCategory.congr_hom
        (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e₁).trans
        (ConcreteCategory.congr_hom
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e₁).symm
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₀) =
        (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₁)
      rw [sset_hom_delta_apply (pullback.snd pA q) (1 : Fin 3) S₀,
        sset_hom_delta_apply (pullback.snd pA q) (1 : Fin 3) S₁, hS₀_snd, hS₁_snd, hαB_d1]
  have hS₀_d0_eq_epb : (pullback pA q).δ (0 : Fin 3) S₀ = e_pb := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₀) = e₁
      rw [sset_hom_delta_apply (pullback.fst pA q) (0 : Fin 3) S₀, hS₀_fst]
      exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e₁
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₀) = e_B
      rw [sset_hom_delta_apply (pullback.snd pA q) (0 : Fin 3) S₀, hS₀_snd, hαB_d0]
  have hF'_S₀_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F'.app (op ⦋2⦌) S₀))) :=
    edgeIsEquivalence_of_edge_eq_local (hS₀_d2_eq.map F')
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
            ← sset_hom_delta_apply F' (2 : Fin 3) S₀])
  have hF'_S₀_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F'.app (op ⦋2⦌) S₀))) :=
    edgeIsEquivalence_of_edge_eq_local hF'_S₁_d1
      (by rw [SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
            ← sset_hom_delta_apply F' (1 : Fin 3) S₁,
            ← sset_hom_delta_apply F' (1 : Fin 3) S₀, hS₀_d1_eq_S₁_d1])
  have hF'_S₀_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F'.app (op ⦋2⦌) S₀))) :=
    edgeIsEquivalence_d0_of_d2_d1_local (F'.app (op ⦋2⦌) S₀) hF'_S₀_d2 hF'_S₀_d1
  exact edgeIsEquivalence_of_edge_eq_local hF'_S₀_d0
    (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
          ← sset_hom_delta_apply F' (0 : Fin 3) S₀, hS₀_d0_eq_epb]
        change F.app (op ⦋1⦌) (isoData.codIso.inv.app (op ⦋1⦌) (isoData.codIso.hom.app (op ⦋1⦌) e)) = F.app (op ⦋1⦌) e
        rw [sset_iso_hom_inv_apply isoData.codIso (op ⦋1⦌) e])

/-- **General corner marking reflection from left-roof base-change edge factorization**:
discharges `hReflect` for `pushoutBaseChangeFirstMap hpo ell` (e.g. `PushoutCornerShape`)
by pairing `(σ₀ e₁, P_B)` and `(σ₁ e₁, α_B)` in `Fun(Δ[1], A) ×_{Fun(Δ[0], A)} B`. -/
theorem pushoutBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization
    {K : SSet.{u}} {v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})} [Mono v]
    {i' g' : (Δ[1] : SSet.{u}) ⟶ K} (hpo : IsPushout v v i' g')
    (hVertSurj : ∀ k : K _⦋0⦌,
      (∃ a : (Δ[1] : SSet.{u}) _⦋0⦌, i'.app (op ⦋0⦌) a = k) ∨
      (∃ b : (Δ[1] : SSet.{u}) _⦋0⦌, g'.app (op ⦋0⦌) b = k))
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hFac : ArrowVertexBaseChangeLeftEdgeFactorization v W ell)
    (Q : SSet.QCat.{u})
    (F : (pushoutBaseChangeQCat v v ell).obj ⟶ Q.obj)
    (hF : InvertsMarkedEdges (pointwiseEdgeMarking K W)
      ((pushoutBaseChangeFirstMap hpo ell).hom ≫ F)) :
    InvertsMarkedEdges (pushoutBaseChangeEdgeMarking v v W ell) F := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  let isoData := cornerFirstMapPullbackIso hpo ell
  let pA := internalHomPrecomp v A.obj
  let r₁ : (ihom (Δ[0] : SSet.{u})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj :=
    (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp v L.obj
  let B := arrowVertexBaseChangeQCat v ell
  let q : B.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj := pullback.fst r₁ pL
  let φ := arrowVertexBaseChangeFirstMap v ell
  have _ : SSet.Quasicategory B.obj := B.property
  have _ : SSet.InnerFibration (pullback.snd pA q) :=
    (qcatIsofibration_pullback_snd pA q (qcatIsofibration_functorQCatRestriction v A)).innerFibration
  have _ : SSet.Quasicategory (pullback pA q) :=
    SSet.quasicategory_of_innerFibration (pullback.snd pA q)
  let codIsoHom : (pushoutBaseChangeQCat v v ell).obj ⟶ pullback pA q := isoData.codIso.hom
  let codIsoInv : pullback pA q ⟶ (pushoutBaseChangeQCat v v ell).obj := isoData.codIso.inv
  let F' : pullback pA q ⟶ Q.obj := codIsoInv ≫ F
  intro e he
  let e_pb : (pullback pA q) _⦋1⦌ := codIsoHom.app (op ⦋1⦌) e
  let e₁ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌ := (pullback.fst pA q).app (op ⦋1⦌) e_pb
  let e_B : B.obj _⦋1⦌ := (pullback.snd pA q).app (op ⦋1⦌) e_pb
  let e0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌ := q.app (op ⦋1⦌) e_B
  have hpA_e1 : pA.app (op ⦋1⦌) e₁ = e0 :=
    sset_hom_eq_apply (pullback.condition (f := pA) (g := q)) (op ⦋1⦌) e_pb
  have he₁ : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked e₁ := by
    have hc : codIsoHom ≫ pullback.fst pA q =
        pullback.fst ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL :=
      pullback.lift_fst _ _ _
    have h1 : e₁ = (pullback.fst ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL).app (op ⦋1⦌) e :=
      sset_hom_eq_apply hc (op ⦋1⦌) e
    rw [h1]
    exact he.1
  have he_B : (arrowVertexBaseChangeEdgeMarking v W ell).marked e_B := by
    constructor
    · change (pointwiseEdgeMarking (Δ[0] : SSet.{u}) W).marked e0
      rw [← hpA_e1]
      exact internalHomPrecomp_preservesPointwiseMarking_local v W e₁ he₁
    · have hc : (codIsoHom ≫ pullback.snd pA q) ≫ pullback.snd r₁ pL =
          pullback.snd ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL := by
        have hs : codIsoHom ≫ pullback.snd pA q =
            pullback.lift
              (pullback.fst ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL ≫ pA)
              (pullback.snd ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL)
              (by
                dsimp only [r₁, pA, pL]
                rw [Category.assoc, ← Category.assoc (internalHomPrecomp v A.obj),
                  show internalHomPrecomp v A.obj ≫ (ihom (Δ[0] : SSet.{u})).map ell.hom =
                      (ihom (Δ[1] : SSet.{u})).map ell.hom ≫ internalHomPrecomp v L.obj by
                    dsimp only [internalHomPrecomp]
                    exact ((MonoidalClosed.pre v).naturality ell.hom).symm,
                  Category.assoc,
                  show internalHomPrecomp v L.obj ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj =
                      internalHomPrecomp v L.obj by
                    rw [internalHomPrecomp_comp_local, Category.id_comp]]
                exact pullback.condition) :=
          pullback.lift_snd _ _ _
        exact (congrArg (· ≫ pullback.snd r₁ pL) hs).trans (pullback.lift_snd _ _ _)
      have h_eq : (pullback.snd ((ihom (Δ[1] : SSet.{u})).map ell.hom ≫ pL) pL).app (op ⦋1⦌) e =
          (pullback.snd r₁ pL).app (op ⦋1⦌) e_B :=
        (sset_hom_eq_apply hc (op ⦋1⦌) e).symm
      exact edgeIsEquivalence_of_edge_eq_local he.2 h_eq
  obtain ⟨sqA, P_B, α_B, hsqA, hPB_fst, hPB_d2_eq, hPB_d0, hαB_fst, hαB_d2, hαB_d1, hαB_d0_eq⟩ :=
    hFac e_B he_B
  -- Build `S₀ = (σ₀ e₁, P_B)` and `S₁ = (σ₁ e₁, α_B)` in `pullback pA q`.
  have hmatch₀ :
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₁) ≫ pA =
        SSet.yonedaEquiv.symm P_B ≫ q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, sset_hom_sigma_apply pA (0 : Fin 2) e₁,
      hpA_e1]
    exact hPB_fst.symm
  have hmatch₁ :
      SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁) ≫ pA =
        SSet.yonedaEquiv.symm α_B ≫ q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, sset_hom_sigma_apply pA (1 : Fin 2) e₁,
      hpA_e1]
    exact hαB_fst.symm
  let S₀ : (pullback pA q) _⦋2⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₁))
      (SSet.yonedaEquiv.symm P_B) hmatch₀)
  let S₁ : (pullback pA q) _⦋2⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁))
      (SSet.yonedaEquiv.symm α_B) hmatch₁)
  have hS₀_fst : (pullback.fst pA q).app (op ⦋2⦌) S₀ =
      ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₁ := by
    change (pullback.fst pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hS₀_snd : (pullback.snd pA q).app (op ⦋2⦌) S₀ = P_B := by
    change (pullback.snd pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hS₁_fst : (pullback.fst pA q).app (op ⦋2⦌) S₁ =
      ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e₁ := by
    change (pullback.fst pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hS₁_snd : (pullback.snd pA q).app (op ⦋2⦌) S₁ = α_B := by
    change (pullback.snd pA q).app (op ⦋2⦌) (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  -- `d₀(S₀)` is in the image of a pointwise `W`-marked edge `e_K` in `Fun(K, A)`.
  have hpA_sqA : pA.app (op ⦋1⦌) sqA = e0 := by
    have hphi_fst : φ.hom ≫ q = pA := pullback.lift_fst _ _ _
    have h1 := (sset_hom_eq_apply hphi_fst (op ⦋1⦌) sqA).symm
    change pA.app (op ⦋1⦌) sqA = q.app (op ⦋1⦌) (φ.hom.app (op ⦋1⦌) sqA) at h1
    rw [h1, ← hPB_d0, sset_hom_delta_apply q (0 : Fin 3) P_B]
    change ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 3) ((pullback.fst r₁ pL).app (op ⦋2⦌) P_B) = e0
    rw [hPB_fst]
    exact ConcreteCategory.congr_hom
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e0
  have heK_match : SSet.yonedaEquiv.symm e₁ ≫ pA = SSet.yonedaEquiv.symm sqA ≫ pA := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hpA_e1, hpA_sqA]
  let eK_pb : (pullback pA pA) _⦋1⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm e₁) (SSet.yonedaEquiv.symm sqA) heK_match)
  let e_K : ((ihom K).obj A.obj) _⦋1⦌ := isoData.domIso.inv.app (op ⦋1⦌) eK_pb
  have heK_marked : (pointwiseEdgeMarking K W).marked e_K := by
    intro k
    rcases hVertSurj k with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hcomp := internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) i' a
      have h1 := sset_hom_eq_apply hcomp.symm (op ⦋1⦌) e_K
      rw [h1]
      change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj a).app (op ⦋1⦌)
        ((internalHomPrecomp i' A.obj).app (op ⦋1⦌) e_K))
      have hi' : (internalHomPrecomp i' A.obj).app (op ⦋1⦌) e_K = e₁ := by
        have hc : isoData.domIso.inv ≫ internalHomPrecomp i' A.obj = pullback.fst pA pA :=
          (ihom_isPullback_of_isPushout hpo A.obj).lift_fst _ _ _
        have h2 := sset_hom_eq_apply hc (op ⦋1⦌) eK_pb
        change (internalHomPrecomp i' A.obj).app (op ⦋1⦌) e_K =
          (pullback.fst pA pA).app (op ⦋1⦌) eK_pb at h2
        rw [h2]
        change (pullback.fst pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _) = e₁
        rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
      rw [hi']
      exact he₁ a
    · have hcomp := internalHomPrecomp_comp_evaluationAtVertex (Q := A.obj) g' b
      have h1 := sset_hom_eq_apply hcomp.symm (op ⦋1⦌) e_K
      rw [h1]
      change W.marked ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj b).app (op ⦋1⦌)
        ((internalHomPrecomp g' A.obj).app (op ⦋1⦌) e_K))
      have hg' : (internalHomPrecomp g' A.obj).app (op ⦋1⦌) e_K = sqA := by
        have hc : isoData.domIso.inv ≫ internalHomPrecomp g' A.obj = pullback.snd pA pA :=
          (ihom_isPullback_of_isPushout hpo A.obj).lift_snd _ _ _
        have h2 := sset_hom_eq_apply hc (op ⦋1⦌) eK_pb
        change (internalHomPrecomp g' A.obj).app (op ⦋1⦌) e_K =
          (pullback.snd pA pA).app (op ⦋1⦌) eK_pb at h2
        rw [h2]
        change (pullback.snd pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _) = sqA
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
      rw [hg']
      exact hsqA b
  have hS₀_d0 : (pullback pA q).δ (0 : Fin 3) S₀ =
      (codIsoHom.app (op ⦋1⦌)) ((pushoutBaseChangeFirstMap hpo ell).hom.app (op ⦋1⦌) e_K) := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₀) = _
      rw [sset_hom_delta_apply (pullback.fst pA q) (0 : Fin 3) S₀, hS₀_fst]
      have hL : ((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 3)
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e₁) = e₁ :=
        ConcreteCategory.congr_hom
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e₁
      rw [hL]
      have hR : ((pushoutBaseChangeFirstMap hpo ell).hom ≫ codIsoHom) ≫ pullback.fst pA q =
          isoData.domIso.hom ≫ pullback.fst pA pA := by
        exact (congrArg (· ≫ pullback.fst pA q) isoData.comm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (isoData.domIso.hom ≫ ·) (pullback.lift_fst _ _ _)))
      have h2 := sset_hom_eq_apply hR (op ⦋1⦌) e_K
      refine Eq.trans ?_ h2.symm
      change e₁ = (pullback.fst pA pA).app (op ⦋1⦌) (isoData.domIso.hom.app (op ⦋1⦌) e_K)
      rw [sset_iso_inv_hom_apply isoData.domIso (op ⦋1⦌) eK_pb]
      change e₁ = (pullback.fst pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₀) = _
      rw [sset_hom_delta_apply (pullback.snd pA q) (0 : Fin 3) S₀, hS₀_snd, hPB_d0]
      have hR : ((pushoutBaseChangeFirstMap hpo ell).hom ≫ codIsoHom) ≫ pullback.snd pA q =
          isoData.domIso.hom ≫ pullback.snd pA pA ≫ φ.hom := by
        exact (congrArg (· ≫ pullback.snd pA q) isoData.comm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (isoData.domIso.hom ≫ ·) (pullback.lift_snd _ _ _)))
      have h2 := sset_hom_eq_apply hR (op ⦋1⦌) e_K
      refine Eq.trans ?_ h2.symm
      change φ.hom.app (op ⦋1⦌) sqA =
        φ.hom.app (op ⦋1⦌) ((pullback.snd pA pA).app (op ⦋1⦌) (isoData.domIso.hom.app (op ⦋1⦌) e_K))
      rw [sset_iso_inv_hom_apply isoData.domIso (op ⦋1⦌) eK_pb]
      congr 1
      change sqA = (pullback.snd pA pA).app (op ⦋1⦌) (SSet.yonedaEquiv _)
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hF'_S₀_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F'.app (op ⦋2⦌) S₀))) := by
    have heq : Q.obj.δ (0 : Fin 3) (F'.app (op ⦋2⦌) S₀) =
        ((pushoutBaseChangeFirstMap hpo ell).hom ≫ F).app (op ⦋1⦌) e_K := by
      rw [← sset_hom_delta_apply F' (0 : Fin 3) S₀, hS₀_d0]
      change F.app (op ⦋1⦌) (isoData.codIso.inv.app (op ⦋1⦌) (isoData.codIso.hom.app (op ⦋1⦌) _)) = _
      rw [sset_iso_hom_inv_apply isoData.codIso (op ⦋1⦌) _]
      rfl
    exact edgeIsEquivalence_of_edge_eq_local (hF e_K heK_marked) heq.symm
  have hS₀_d2_eq : EdgeIsEquivalence (SSet.Edge.mk' ((pullback pA q).δ (2 : Fin 3) S₀)) := by
    apply edgeIsEquivalence_pullback_fst_functorRestriction (X := B) (A := A) v q
    · have h1 : (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₀) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
            (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e₁) := by
        rw [sset_hom_delta_apply (pullback.fst pA q) (2 : Fin 3) S₀, hS₀_fst]
        exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_of_gt
          (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e₁
      exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) h1.symm
    · have h2 : (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₀) =
          B.obj.δ (2 : Fin 3) P_B := by
        rw [sset_hom_delta_apply (pullback.snd pA q) (2 : Fin 3) S₀, hS₀_snd]
      exact edgeIsEquivalence_of_edge_eq_local hPB_d2_eq h2.symm
  have hF'_S₀_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F'.app (op ⦋2⦌) S₀))) :=
    edgeIsEquivalence_of_edge_eq_local (hS₀_d2_eq.map F')
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
            ← sset_hom_delta_apply F' (2 : Fin 3) S₀])
  have hF'_S₀_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F'.app (op ⦋2⦌) S₀))) :=
    edgeIsEquivalence_d1_of_d2_d0_local (F'.app (op ⦋2⦌) S₀) hF'_S₀_d2 hF'_S₀_d0
  -- Now 2-out-of-3 on `F'(S₁)` yields `EdgeIsEquivalence (F(e))`.
  have hS₁_d0_eq : EdgeIsEquivalence (SSet.Edge.mk' ((pullback pA q).δ (0 : Fin 3) S₁)) := by
    apply edgeIsEquivalence_pullback_fst_functorRestriction (X := B) (A := A) v q
    · have h1 : (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₁) =
          ((ihom (Δ[1] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
            (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e₁) := by
        rw [sset_hom_delta_apply (pullback.fst pA q) (0 : Fin 3) S₁, hS₁_fst]
        exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_of_le
          (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e₁
      exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) h1.symm
    · have h2 : (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (0 : Fin 3) S₁) =
          B.obj.δ (0 : Fin 3) α_B := by
        rw [sset_hom_delta_apply (pullback.snd pA q) (0 : Fin 3) S₁, hS₁_snd]
      exact edgeIsEquivalence_of_edge_eq_local hαB_d0_eq h2.symm
  have hS₁_d1_eq_S₀_d1 : (pullback pA q).δ (1 : Fin 3) S₁ = (pullback pA q).δ (1 : Fin 3) S₀ := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₁) =
        (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₀)
      rw [sset_hom_delta_apply (pullback.fst pA q) (1 : Fin 3) S₁,
        sset_hom_delta_apply (pullback.fst pA q) (1 : Fin 3) S₀, hS₁_fst, hS₀_fst]
      exact (ConcreteCategory.congr_hom
        (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e₁).trans
        (ConcreteCategory.congr_hom
          (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e₁).symm
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₁) =
        (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (1 : Fin 3) S₀)
      rw [sset_hom_delta_apply (pullback.snd pA q) (1 : Fin 3) S₁,
        sset_hom_delta_apply (pullback.snd pA q) (1 : Fin 3) S₀, hS₁_snd, hS₀_snd, hαB_d1]
  have hS₁_d2_eq_epb : (pullback pA q).δ (2 : Fin 3) S₁ = e_pb := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.fst pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₁) = e₁
      rw [sset_hom_delta_apply (pullback.fst pA q) (2 : Fin 3) S₁, hS₁_fst]
      exact ConcreteCategory.congr_hom (((ihom (Δ[1] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e₁
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      change (pullback.snd pA q).app (op ⦋1⦌) ((pullback pA q).δ (2 : Fin 3) S₁) = e_B
      rw [sset_hom_delta_apply (pullback.snd pA q) (2 : Fin 3) S₁, hS₁_snd, hαB_d2]
  have hF'_S₁_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F'.app (op ⦋2⦌) S₁))) :=
    edgeIsEquivalence_of_edge_eq_local (hS₁_d0_eq.map F')
      (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
            ← sset_hom_delta_apply F' (0 : Fin 3) S₁])
  have hF'_S₁_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F'.app (op ⦋2⦌) S₁))) :=
    edgeIsEquivalence_of_edge_eq_local hF'_S₀_d1
      (by rw [SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
            ← sset_hom_delta_apply F' (1 : Fin 3) S₀,
            ← sset_hom_delta_apply F' (1 : Fin 3) S₁, hS₁_d1_eq_S₀_d1])
  have hF'_S₁_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F'.app (op ⦋2⦌) S₁))) :=
    edgeIsEquivalence_d2_of_d1_d0_local (F'.app (op ⦋2⦌) S₁) hF'_S₁_d1 hF'_S₁_d0
  exact edgeIsEquivalence_of_edge_eq_local hF'_S₁_d2
    (by rw [SSet.Edge.map_edge, SSet.Edge.mk'_edge, SSet.Edge.mk'_edge,
          ← sset_hom_delta_apply F' (2 : Fin 3) S₁, hS₁_d2_eq_epb]
        change F.app (op ⦋1⦌) (isoData.codIso.inv.app (op ⦋1⦌) (isoData.codIso.hom.app (op ⦋1⦌) e)) = F.app (op ⦋1⦌) e
        rw [sset_iso_hom_inv_apply isoData.codIso (op ⦋1⦌) e])

end CornerBaseChangeMarkingReflection

section DirectDGCornerReflection

private lemma yonedaEquiv_delta_comp_sec4 {Q : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) = Q.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  change f.app (op ⦋n⦌) (Δ[n + 1].δ i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))) =
    Q.δ i (f.app (op ⦋n + 1⦌) (SSet.yonedaEquiv (𝟙 Δ[n + 1])))
  exact SSet.δ_naturality_apply f i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))

private lemma edge_id_yonedaEquiv_sec4 {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id x).edge =
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hfrom : SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = SSet.stdSimplex.σ (0 : Fin 1) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hfrom]
  change X.σ (0 : Fin 1) x =
    (SSet.yonedaEquiv.symm x).app (op ⦋1⦌) (Δ[0].σ (0 : Fin 1) (SSet.yonedaEquiv (𝟙 Δ[0])))
  rw [SSet.σ_naturality_apply]
  congr 1
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv x).symm

private lemma constSimplex_comp_delta_sec4 {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (x : X _⦋0⦌) :
    SSet.stdSimplex.δ i ≫ SSet.stdSimplex.isTerminalObj₀.from (Δ[n + 1] : SSet.{u}) ≫
        SSet.yonedaEquiv.symm x =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ SSet.yonedaEquiv.symm x := by
  rw [← Category.assoc]
  exact congrArg (· ≫ SSet.yonedaEquiv.symm x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private lemma hom_apply_eq_sec4 {α β : Type u} {f g : α ⟶ β} (h : f = g) (x : α) :
    f x = g x := congrArg (fun k ↦ k x) h

private lemma natTrans_delta_apply_sec4 {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    Y.δ i (f.app (op ⦋n + 1⦌) x) = f.app (op ⦋n⦌) (X.δ i x) :=
  (hom_apply_eq_sec4 (f.naturality (SimplexCategory.δ i).op) x).symm

private lemma ihom_stdSimplexZero_hom_ext_sec4 {K X : SSet.{u}}
    {f g : K ⟶ (ihom (Δ[0] : SSet.{u})).obj X}
    (h : f ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        g ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) : f = g := by
  apply MonoidalClosed.uncurry_injective
  ext U ⟨a, b⟩
  have ha : a = (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    have h1 : ((SSet.stdSimplex.objEquiv a).toOrderHom k).val = 0 := by
      have hlt := ((SSet.stdSimplex.objEquiv a).toOrderHom k).isLt
      change _ < 1 at hlt; omega
    have h2 : ((SSet.stdSimplex.objEquiv ((Δ[0] : SSet.{u}).map
        (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).toOrderHom k).val = 0 := by
      have hlt := ((SSet.stdSimplex.objEquiv ((Δ[0] : SSet.{u}).map
        (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)))).toOrderHom k).isLt
      change _ < 1 at hlt; omega
    exact h1.trans h2.symm
  rw [ha]
  exact congrArg (fun φ ↦ φ.app U b) h

private lemma internalHomPrecomp_delta0_comp_eval0_sec4 (X : SSet.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
  internalHomPrecomp_comp_evaluationAtVertex (Q := X)
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma internalHomPrecomp_delta1_comp_eval0_sec4 (X : SSet.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
  internalHomPrecomp_comp_evaluationAtVertex (Q := X)
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma internalHomPrecomp_id_comp_eval0_sec4 (X : SSet.{u}) :
    internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
  internalHomPrecomp_comp_evaluationAtVertex (Q := X) (𝟙 (Δ[0] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma ihom_map_comp_eval_sec4 {K X Y : SSet.{u}} (f : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map f ≫ internalHomEvaluationAtVertex K Y k =
      internalHomEvaluationAtVertex K X k ≫ f := by
  symm
  unfold internalHomEvaluationAtVertex
  rw [Category.assoc, Category.assoc]
  have hev : (ihom.ev K).app X ≫ f = (K ◁ (ihom K).map f) ≫ (ihom.ev K).app Y := by simp
  rw [hev]
  have hcomm : (K.unitHomEquiv.symm k ⊗ₘ 𝟙 ((ihom K).obj X)) ≫ (K ◁ (ihom K).map f) =
      ((𝟙_ SSet.{u}) ◁ (ihom K).map f) ≫ (K.unitHomEquiv.symm k ⊗ₘ 𝟙 ((ihom K).obj Y)) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.id_comp,
      ← MonoidalCategory.whisker_exchange, ← Category.assoc, Category.assoc]
    simp
  rw [← Category.assoc (K.unitHomEquiv.symm k ⊗ₘ _), hcomm, Category.assoc,
    ← Category.assoc ((λ_ ((ihom K).obj X)).inv) ((𝟙_ SSet.{u}) ◁ (ihom K).map f),
    ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]

private lemma ihom_map_comp_eval0_sec4 {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[0] : SSet.{u})).map f ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Y
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ f :=
  ihom_map_comp_eval_sec4 f (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma arrowVertexOfEdge_eval1_sec4 {X : SSet.{u}} (f : X _⦋1⦌) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      X.δ (0 : Fin 2) f := by
  have h : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f) := by
    have h1 : SSet.unitHomEquiv X
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) := rfl
    rw [← h1]
    have h2 : MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
        internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
        (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
          SSet.yonedaEquiv.symm f := by
      unfold internalHomEvaluationAtVertex MonoidalClosed.curry'
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
        Category.assoc, Category.assoc, ← Category.assoc ((𝟙_ SSet.{u}) ◁ _),
        MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
        ← Category.assoc, ← Category.assoc]
      have hlr : (λ_ (𝟙_ SSet.{u})).inv = (ρ_ (𝟙_ SSet.{u})).inv :=
        MonoidalCategory.unitors_inv_equal
      rw [hlr, ← MonoidalCategory.rightUnitor_inv_naturality]; simp
    rw [h2]
    change ((SSet.yonedaEquiv.symm f).app (op ⦋0⦌))
      (((Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app
        (op ⦋0⦌) PUnit.unit) = _
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    have hk : k.val = 0 := by have := k.isLt; change _ < 1 at this; omega
    have hk0 : k = 0 := Fin.ext hk
    subst hk0
    rfl
  rw [h, yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]

private lemma arrowVertexOfEdge_eval0_sec4 {X : SSet.{u}} (f : X _⦋1⦌) :
    (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      X.δ (1 : Fin 2) f := by
  have h : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f) := by
    have h1 : SSet.unitHomEquiv X
        (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
          internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌) (arrowVertexOfEdge f) := rfl
    rw [← h1]
    have h2 : MonoidalClosed.curry' (SSet.yonedaEquiv.symm f) ≫
        internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
        (Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          SSet.yonedaEquiv.symm f := by
      unfold internalHomEvaluationAtVertex MonoidalClosed.curry'
      rw [← Category.assoc, ← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality,
        Category.assoc, Category.assoc, ← Category.assoc ((𝟙_ SSet.{u}) ◁ _),
        MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id, Category.comp_id,
        MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
        ← Category.assoc, ← Category.assoc]
      have hlr : (λ_ (𝟙_ SSet.{u})).inv = (ρ_ (𝟙_ SSet.{u})).inv :=
        MonoidalCategory.unitors_inv_equal
      rw [hlr, ← MonoidalCategory.rightUnitor_inv_naturality]; simp
    rw [h2]
    change ((SSet.yonedaEquiv.symm f).app (op ⦋0⦌))
      (((Δ[1] : SSet.{u}).unitHomEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app
        (op ⦋0⦌) PUnit.unit) = _
    rw [SSet.yonedaEquiv_comp]
    congr 1
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    have hk : k.val = 0 := by have := k.isLt; change _ < 1 at this; omega
    have hk0 : k = 0 := Fin.ext hk
    subst hk0
    rfl
  rw [h, yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]

private lemma arrowVertexOfEdge_injective_sec4 {Q : SSet.{u}} {e₁ e₂ : Q _⦋1⦌}
    (h : arrowVertexOfEdge e₁ = arrowVertexOfEdge e₂) : e₁ = e₂ := by
  unfold arrowVertexOfEdge at h
  have h1 := (SSet.unitHomEquiv _).injective h
  have h2 := congrArg MonoidalClosed.uncurry h1
  unfold MonoidalClosed.curry' at h2
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at h2
  exact SSet.yonedaEquiv.symm.injective ((cancel_epi (ρ_ (Δ[1] : SSet.{u})).hom).mp h2)

private lemma quasicategory_of_iso_sec4 {X Y : SSet.{u}} (e : X ≅ Y) [SSet.Quasicategory Y] :
    SSet.Quasicategory X :=
  { hornFilling' := fun _ _ f h0 hn ↦ by
      obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hn (f ≫ e.hom)
      exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg, Category.assoc, e.hom_inv_id, Category.comp_id]⟩ }

private lemma castEndpoints_edge_sec4 {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (h₀ : y₀ = x₀) (h₁ : y₁ = x₁) (e : SSet.Edge x₀ x₁) :
    (SSet.Edge.castEndpoints h₀ h₁ e).edge = e.edge := by
  subst h₀; subst h₁; rfl

private lemma ihom_arrow_edgeIsEquivalence_of_eval0_eval1_sec4
    {Q : SSet.QCat.{u}} (e : ((ihom (Δ[1] : SSet.{u})).obj Q.obj) _⦋1⦌)
    (h0 : EdgeIsEquivalence ((SSet.Edge.mk' e).map
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))))
    (h1 : EdgeIsEquivalence ((SSet.Edge.mk' e).map
      (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))))) :
    EdgeIsEquivalence (SSet.Edge.mk' e) := by
  let _ : SSet.Quasicategory Q.obj := Q.property
  let _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj Q.obj) := quasicategory_ihom
  let KQ : SSet.QCat.{u} := ⟨(Δ[1] : SSet.{u}), quasicategory_of_iso_sec4 (SSet.stdSimplex.isoNerve 1)⟩
  let v₀ := ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (1 : Fin 2) e
  let v₁ := ((ihom (Δ[1] : SSet.{u})).obj Q.obj).δ (0 : Fin 2) e
  let f : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₀))
  let g : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₁))
  have hf : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom) = v₀ := by
    change SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₀))) = v₀
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hg : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom) = v₁ := by
    change SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u})).obj Q.obj)).symm v₁))) = v₁
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge
      (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.castEndpoints hf hg (SSet.Edge.mk' e)
  have he' : EdgeIsEquivalence e' := by
    apply internalHomPointwiseEquivalence
    intro k
    have hk : k = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∨
        k = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
      have hlt : (SSet.stdSimplex.obj₀Equiv k).val < 2 := (SSet.stdSimplex.obj₀Equiv k).isLt
      by_cases hzero : (SSet.stdSimplex.obj₀Equiv k).val = 0
      · left
        exact SSet.stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hzero)
      · right
        have hone : (SSet.stdSimplex.obj₀Equiv k).val = 1 := by omega
        exact SSet.stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; exact Fin.ext hone)
    rcases hk with rfl | rfl
    · have hedge : (internalHomEdgeApp e' (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).edge =
          ((SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge := by
        unfold internalHomEdgeApp
        rw [castEndpoints_edge_sec4]
        exact congrArg
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌))
          (castEndpoints_edge_sec4 hf hg (SSet.Edge.mk' e))
      exact edgeIsEquivalence_of_edge_eq_local h0 hedge.symm
    · have hedge : (internalHomEdgeApp e' (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).edge =
          ((SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge := by
        unfold internalHomEdgeApp
        rw [castEndpoints_edge_sec4]
        exact congrArg
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌))
          (castEndpoints_edge_sec4 hf hg (SSet.Edge.mk' e))
      exact edgeIsEquivalence_of_edge_eq_local h1 hedge.symm
  exact edgeIsEquivalence_of_edge_eq_local he' (castEndpoints_edge_sec4 hf hg (SSet.Edge.mk' e))

private lemma arrowSquareMap_comp_ihom_map_sec4 {P Q : SSet.{u}} (F : P ⟶ Q)
    (σ₀ σ₁ : P _⦋2⦌) (hdiag : P.δ (1 : Fin 3) σ₀ = P.δ (1 : Fin 3) σ₁)
    (hdiag' : Q.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ₀) = Q.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ₁)) :
    arrowSquareMap (F.app (op ⦋2⦌) σ₀) (F.app (op ⦋2⦌) σ₁) hdiag' =
      arrowSquareMap σ₀ σ₁ hdiag ≫ (ihom (Δ[1] : SSet.{u})).map F := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact (arrowSquareMap_map F σ₀ σ₁ hdiag).symm

private lemma pullback_horn21_lift_over_sec4 {X Y Z : SSet.{u}}
    (r₁ : X ⟶ Z) (pL : Y ⟶ Z) [SSet.InnerFibration pL]
    (u v : (pullback r₁ pL) _⦋1⦌) (t : X _⦋2⦌)
    (huv : (pullback r₁ pL).δ (0 : Fin 2) u = (pullback r₁ pL).δ (1 : Fin 2) v)
    (hu : (pullback.fst r₁ pL).app (op ⦋1⦌) u = X.δ (2 : Fin 3) t)
    (hv : (pullback.fst r₁ pL).app (op ⦋1⦌) v = X.δ (0 : Fin 3) t) :
    ∃ α : (pullback r₁ pL) _⦋2⦌,
      (pullback r₁ pL).δ (2 : Fin 3) α = u ∧
      (pullback r₁ pL).δ (0 : Fin 3) α = v ∧
      (pullback.fst r₁ pL).app (op ⦋2⦌) α = t := by
  have huvY : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u ≫ pullback.snd r₁ pL =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm v ≫ pullback.snd r₁ pL := by
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    exact congrArg ((pullback.snd r₁ pL).app (op ⦋0⦌)) huv
  let hornY : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ Y :=
    SSet.horn₂₁.isPushout.desc
      (SSet.yonedaEquiv.symm u ≫ pullback.snd r₁ pL)
      (SSet.yonedaEquiv.symm v ≫ pullback.snd r₁ pL) huvY
  have hsq : CommSq hornY (SSet.horn.{u} 2 (1 : Fin 3)).ι pL (SSet.yonedaEquiv.symm t ≫ r₁) := by
    constructor
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, Category.assoc, pullback.condition.symm,
        ← Category.assoc]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
      rw [← Category.assoc, ← Category.assoc, hι]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_delta_comp_sec4,
        Equiv.apply_symm_apply]
      exact hu
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, Category.assoc, pullback.condition.symm,
        ← Category.assoc]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
      rw [← Category.assoc, ← Category.assoc, hι]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_delta_comp_sec4,
        Equiv.apply_symm_apply]
      exact hv
  have : HasLiftingProperty (SSet.horn.{u} 2 (1 : Fin 3)).ι pL :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let αY : (Δ[2] : SSet.{u}) ⟶ Y := hsq.lift
  let α_map : (Δ[2] : SSet.{u}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.yonedaEquiv.symm t) αY hsq.fac_right.symm
  refine ⟨SSet.yonedaEquiv α_map, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_delta_comp_sec4]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hu.symm
    · rw [Category.assoc, pullback.lift_snd]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
      rw [← hι, Category.assoc, hsq.fac_left, SSet.horn₂₁.isPushout.inl_desc]
  · rw [← yonedaEquiv_delta_comp_sec4]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hv.symm
    · rw [Category.assoc, pullback.lift_snd]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
      rw [← hι, Category.assoc, hsq.fac_left, SSet.horn₂₁.isPushout.inr_desc]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

private lemma exists_directDG_vertex_lift_sec4 (x : directDGEquivalenceForcingQCat.obj _⦋0⦌) :
    ∃ X : DirectDGSimplicialCategory,
      directDGCoherentNerveToLocalizedQCat.app (op ⦋0⦌)
        (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
          (CategoryTheory.nerveEquiv.symm X)) = x := by
  obtain ⟨x₀, hx₀⟩ := directDGCoherentNerveToLocalizedQCat_vertex_bijective.2 x
  obtain ⟨X, hX⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject x₀)
  refine ⟨X, ?_⟩
  have hx₀' : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X) = x₀ := congrArg (fun a ↦ a.as.as) hX
  rw [hx₀', hx₀]

private lemma exists_targetBaseChange_vertical_equiv_sec4
    (b : (arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj _⦋0⦌) :
    let v := (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    let ell := directDGCoherentNerveToLocalizedQCatMap
    let A := directDGHomotopyCoherentNerveQCat
    let L := directDGEquivalenceForcingQCat
    let B := arrowVertexBaseChangeQCat v ell
    let r₁ := (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
    let pL := internalHomPrecomp v L.obj
    ∃ (f_A : A.obj _⦋1⦌) (σ : B.obj _⦋1⦌),
      B.obj.δ (1 : Fin 2) σ =
        (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) ∧
      B.obj.δ (0 : Fin 2) σ = b ∧
      (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) ((pullback.fst r₁ pL).app (op ⦋0⦌) b) ∧
      EdgeIsEquivalence (SSet.Edge.mk' σ) := by
  intro v ell A L B r₁ pL
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj A.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let a0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋0⦌ := (pullback.fst r₁ pL).app (op ⦋0⦌) b
  let zA : A.obj _⦋0⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) a0
  obtain ⟨Y, hY_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject zA)
  have hY : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm Y) = zA := congrArg (fun u ↦ u.as.as) hY_ho
  obtain ⟨e_L, he_L⟩ := arrowVertexOfEdge_surj ((pullback.snd r₁ pL).app (op ⦋0⦌) b)
  have he_L_tgt : L.obj.δ (0 : Fin 2) e_L = ell.hom.app (op ⦋0⦌) zA := by
    rw [← arrowVertexOfEdge_eval1_sec4, he_L]
    have hpb := congrArg (fun φ ↦ φ.app (op ⦋0⦌) b) (pullback.condition (f := r₁) (g := pL))
    have h1 := congrArg
      ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)) hpb.symm
    have hlhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL ≫ pL).app (op ⦋0⦌) b) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL).app (op ⦋0⦌) b) := by
      change ((pullback.snd r₁ pL ≫ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc, internalHomPrecomp_delta0_comp_eval0_sec4]; rfl
    have hrhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.fst r₁ pL ≫ r₁).app (op ⦋0⦌) b) =
        ell.hom.app (op ⦋0⦌) zA := by
      change ((pullback.fst r₁ pL ≫ r₁) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc]; dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0_sec4, ihom_map_comp_eval0_sec4]; rfl
    rw [← hlhs, ← hrhs]; exact h1
  let xL : L.obj _⦋0⦌ := L.obj.δ (1 : Fin 2) e_L
  obtain ⟨X, hX⟩ := exists_directDG_vertex_lift_sec4 xL
  have hY_L : ell.hom.app (op ⦋0⦌)
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y)) = L.obj.δ (0 : Fin 2) e_L := by
    rw [hY, he_L_tgt]
  let eEdge : SSet.Edge
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)))
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y))) :=
    SSet.Edge.mk e_L hX.symm hY_L.symm
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  obtain ⟨P, w, f, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_rightRoof_ordinary (X := X) (Y := Y) (edgeHomotopyClass eEdge)
  let f_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let ew := ((CategoryTheory.nerve.edgeMk w).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  let ef := ((CategoryTheory.nerve.edgeMk f).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csBot : SSet.Edge.CompStruct ew eEdge ef := compStructOfHomotopyCompEq ew eEdge ef hroof
  let csTop : SSet.Edge.CompStruct ef (SSet.Edge.id _) ef := SSet.Edge.CompStruct.compId ef
  have hdiag : L.obj.δ (1 : Fin 3) csTop.simplex = L.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sqL := arrowSquareMap csTop.simplex csBot.simplex hdiag
  have hcompat : (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) ≫ r₁ =
      sqL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext_sec4
    rw [Category.assoc, Category.assoc, Category.assoc sqL, internalHomPrecomp_delta0_comp_eval0_sec4]
    have hr₁_ev : r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0_sec4, ihom_map_comp_eval0_sec4]
    rw [hr₁_ev]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp sqL, arrowSquareMap_eval1, csTop.d₀]
    rw [← Category.assoc, ← edge_id_yonedaEquiv_sec4, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    have hid_map : ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom).app (op ⦋1⦌))
        (SSet.Edge.id a0).edge = (SSet.Edge.id (ell.hom.app (op ⦋0⦌) zA)).edge := by
      exact congrArg SSet.Edge.edge (SSet.Edge.map_id a0
        (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom))
    rw [hid_map, hY]; rfl
  let σ_map : (Δ[1] : SSet.{1}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) sqL hcompat
  let σ : (pullback r₁ pL) _⦋1⦌ := SSet.yonedaEquiv σ_map
  have hσ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) a0 := by
    change ((pullback.fst r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, ← edge_id_yonedaEquiv_sec4,
      Equiv.apply_symm_apply]; rfl
  have hσ_snd : (pullback.snd r₁ pL).app (op ⦋1⦌) σ = SSet.yonedaEquiv sqL := by
    change ((pullback.snd r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hsqL_equiv : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv sqL)) := by
    apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1_sec4
    · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge = ew.edge :=
        (arrowSquareMap_eval0 csTop.simplex csBot.simplex hdiag).trans csBot.d₂
      exact edgeIsEquivalence_of_edge_eq_local
        (directDGOrdinaryNerveToLocalizedQCat_inverts_generated w hw) hev0.symm
    · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge =
          (SSet.Edge.id (ell.hom.app (op ⦋0⦌)
            (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
              (CategoryTheory.nerveEquiv.symm Y)))).edge :=
        (arrowSquareMap_eval1 csTop.simplex csBot.simplex hdiag).trans csTop.d₀
      exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) hev1.symm
  have hσ_equiv : EdgeIsEquivalence (SSet.Edge.mk' σ) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
    exact pullback_vertical_edge_isEquivalence r₁ pL σ a0 hσ_fst
      (edgeIsEquivalence_of_edge_eq_local hsqL_equiv hσ_snd.symm)
  have hσ_d1 : (pullback r₁ pL).δ (1 : Fin 2) σ =
      (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_sec4]
      apply ihom_stdSimplexZero_hom_ext_sec4
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hfst_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL =
          internalHomPrecomp v A.obj := pullback.lift_fst _ _ _
      have h2 : (SSet.yonedaEquiv.symm ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌)
            (arrowVertexOfEdge f_A)) ≫ pullback.fst r₁ pL) ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
          SSet.yonedaEquiv.symm (A.obj.δ (0 : Fin 2) f_A) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change (((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL) ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
        erw [hfst_phi]
        change (internalHomPrecomp (SSet.stdSimplex.δ 0) A.obj ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
        rw [internalHomPrecomp_delta0_comp_eval0_sec4]
        exact arrowVertexOfEdge_eval1_sec4 f_A
      erw [h2, Equiv.apply_symm_apply]
      have hf_tgt : A.obj.δ (0 : Fin 2) f_A = zA := by
        rw [← hY]
        exact ((CategoryTheory.nerve.edgeMk f).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).tgt_eq
      exact hf_tgt.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowSquareMap_src, csTop.d₂, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      have hsnd_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      change arrowVertexOfEdge ef.edge =
        ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌)
          (arrowVertexOfEdge f_A)
      rw [hsnd_phi]
      unfold arrowVertexOfEdge
      change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm ef.edge)) =
        SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom)
      congr 1
      apply MonoidalClosed.uncurry_injective
      unfold MonoidalClosed.curry'
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U ⟨u, _⟩
      change (SSet.yonedaEquiv.symm ef.edge).app U u =
        ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u)
      have hef_eq : SSet.yonedaEquiv.symm ef.edge = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hef_eq]; rfl
  have hσ_d0 : (pullback r₁ pL).δ (0 : Fin 2) σ = b := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_sec4]
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowSquareMap_tgt, csBot.d₀, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      exact he_L
  exact ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩

private lemma exists_sourceBaseChange_vertical_equiv_sec4
    (b : (arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj _⦋0⦌) :
    let v := (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    let ell := directDGCoherentNerveToLocalizedQCatMap
    let A := directDGHomotopyCoherentNerveQCat
    let L := directDGEquivalenceForcingQCat
    let B := arrowVertexBaseChangeQCat v ell
    let r₁ := (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
    let pL := internalHomPrecomp v L.obj
    ∃ (f_A : A.obj _⦋1⦌) (σ : B.obj _⦋1⦌),
      B.obj.δ (1 : Fin 2) σ = b ∧
      B.obj.δ (0 : Fin 2) σ =
        (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) ∧
      (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) ((pullback.fst r₁ pL).app (op ⦋0⦌) b) ∧
      EdgeIsEquivalence (SSet.Edge.mk' σ) := by
  intro v ell A L B r₁ pL
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj A.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{1})).obj L.obj) := quasicategory_ihom
  let a0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋0⦌ := (pullback.fst r₁ pL).app (op ⦋0⦌) b
  let zA : A.obj _⦋0⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) a0
  obtain ⟨X, hX_ho⟩ := directDGOrdinaryHomotopyFunctor_obj_surjective (homotopyObject zA)
  have hX : directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
      (CategoryTheory.nerveEquiv.symm X) = zA := congrArg (fun u ↦ u.as.as) hX_ho
  obtain ⟨e_L, he_L⟩ := arrowVertexOfEdge_surj ((pullback.snd r₁ pL).app (op ⦋0⦌) b)
  have he_L_src : L.obj.δ (1 : Fin 2) e_L = ell.hom.app (op ⦋0⦌) zA := by
    rw [← arrowVertexOfEdge_eval0_sec4, he_L]
    have hpb := congrArg (fun φ ↦ φ.app (op ⦋0⦌) b) (pullback.condition (f := r₁) (g := pL))
    have h1 := congrArg
      ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)) hpb.symm
    have hlhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL ≫ pL).app (op ⦋0⦌) b) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL).app (op ⦋0⦌) b) := by
      change ((pullback.snd r₁ pL ≫ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc, internalHomPrecomp_delta1_comp_eval0_sec4]; rfl
    have hrhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.fst r₁ pL ≫ r₁).app (op ⦋0⦌) b) =
        ell.hom.app (op ⦋0⦌) zA := by
      change ((pullback.fst r₁ pL ≫ r₁) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc]; dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0_sec4, ihom_map_comp_eval0_sec4]; rfl
    rw [← hlhs, ← hrhs]; exact h1
  let yL : L.obj _⦋0⦌ := L.obj.δ (0 : Fin 2) e_L
  obtain ⟨Y, hY⟩ := exists_directDG_vertex_lift_sec4 yL
  have hX_L : ell.hom.app (op ⦋0⦌)
      (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)) = L.obj.δ (1 : Fin 2) e_L := by
    rw [hX, he_L_src]
  let eEdge : SSet.Edge
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm X)))
      (ell.hom.app (op ⦋0⦌) (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm Y))) :=
    SSet.Edge.mk e_L hX_L.symm hY.symm
  let L_ho := (SSet.hoFunctor.map ell.hom).toFunctor
  obtain ⟨Q, f, w, hw, hroof⟩ :=
    directDGEquivalenceForcing_ho_leftRoof_ordinary (X := X) (Y := Y) (edgeHomotopyClass eEdge)
  let f_A : A.obj _⦋1⦌ :=
    ((CategoryTheory.nerve.edgeMk f).map directDGOrdinaryNerveToHomotopyCoherentNerve).edge
  let ew := ((CategoryTheory.nerve.edgeMk w).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  let ef := ((CategoryTheory.nerve.edgeMk f).map
    directDGOrdinaryNerveToHomotopyCoherentNerve).map ell.hom
  have hew_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map w) = edgeHomotopyClass ew :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  have hef_map : L_ho.map (directDGOrdinaryHomotopyFunctor.map f) = edgeHomotopyClass ef :=
    SSet.Truncated.mapHomotopyCategory_homMk _ _
  rw [hew_map, hef_map] at hroof
  let csTop : SSet.Edge.CompStruct eEdge ew ef := compStructOfHomotopyCompEq eEdge ew ef hroof
  let csBot : SSet.Edge.CompStruct (SSet.Edge.id _) ef ef := SSet.Edge.CompStruct.idComp ef
  have hdiag : L.obj.δ (1 : Fin 3) csTop.simplex = L.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sqL := arrowSquareMap csTop.simplex csBot.simplex hdiag
  have hcompat : (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) ≫ r₁ =
      sqL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext_sec4
    rw [Category.assoc, Category.assoc, Category.assoc sqL, internalHomPrecomp_delta1_comp_eval0_sec4]
    have hr₁_ev : r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0_sec4, ihom_map_comp_eval0_sec4]
    rw [hr₁_ev]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp sqL, arrowSquareMap_eval0, csBot.d₂]
    rw [← Category.assoc, ← edge_id_yonedaEquiv_sec4, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    have hid_map : ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom).app (op ⦋1⦌))
        (SSet.Edge.id a0).edge = (SSet.Edge.id (ell.hom.app (op ⦋0⦌) zA)).edge := by
      exact congrArg SSet.Edge.edge (SSet.Edge.map_id a0
        (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom))
    rw [hid_map, hX]; rfl
  let σ_map : (Δ[1] : SSet.{1}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) sqL hcompat
  let σ : (pullback r₁ pL) _⦋1⦌ := SSet.yonedaEquiv σ_map
  have hσ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1) a0 := by
    change ((pullback.fst r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, ← edge_id_yonedaEquiv_sec4,
      Equiv.apply_symm_apply]; rfl
  have hσ_snd : (pullback.snd r₁ pL).app (op ⦋1⦌) σ = SSet.yonedaEquiv sqL := by
    change ((pullback.snd r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hsqL_equiv : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv sqL)) := by
    apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1_sec4
    · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
          (SSet.Edge.id (ell.hom.app (op ⦋0⦌)
            (directDGOrdinaryNerveToHomotopyCoherentNerve.app (op ⦋0⦌)
              (CategoryTheory.nerveEquiv.symm X)))).edge :=
        (arrowSquareMap_eval0 csTop.simplex csBot.simplex hdiag).trans csBot.d₂
      exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) hev0.symm
    · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge = ew.edge :=
        (arrowSquareMap_eval1 csTop.simplex csBot.simplex hdiag).trans csTop.d₀
      exact edgeIsEquivalence_of_edge_eq_local
        (directDGOrdinaryNerveToLocalizedQCat_inverts_generated w hw) hev1.symm
  have hσ_equiv : EdgeIsEquivalence (SSet.Edge.mk' σ) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
    exact pullback_vertical_edge_isEquivalence r₁ pL σ a0 hσ_fst
      (edgeIsEquivalence_of_edge_eq_local hsqL_equiv hσ_snd.symm)
  have hσ_d1 : (pullback r₁ pL).δ (1 : Fin 2) σ = b := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_sec4]
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowSquareMap_src, csTop.d₂, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      exact he_L
  have hσ_d0 : (pullback r₁ pL).δ (0 : Fin 2) σ =
      (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, constSimplex_comp_delta_sec4]
      apply ihom_stdSimplexZero_hom_ext_sec4
      apply SSet.yonedaEquiv.injective
      have hid0 : SSet.stdSimplex.isTerminalObj₀.from Δ[0] = 𝟙 (Δ[0] : SSet.{1}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hid0, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hfst_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL =
          internalHomPrecomp v A.obj := pullback.lift_fst _ _ _
      have h2 : (SSet.yonedaEquiv.symm ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌)
            (arrowVertexOfEdge f_A)) ≫ pullback.fst r₁ pL) ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
          SSet.yonedaEquiv.symm (A.obj.δ (1 : Fin 2) f_A) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change (((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL) ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
        erw [hfst_phi]
        change (internalHomPrecomp (SSet.stdSimplex.δ 1) A.obj ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
        rw [internalHomPrecomp_delta1_comp_eval0_sec4]
        exact arrowVertexOfEdge_eval0_sec4 f_A
      erw [h2, Equiv.apply_symm_apply]
      have hf_src : A.obj.δ (1 : Fin 2) f_A = zA := by
        rw [← hX]
        exact ((CategoryTheory.nerve.edgeMk f).map
          directDGOrdinaryNerveToHomotopyCoherentNerve).src_eq
      exact hf_src.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowSquareMap_tgt, csBot.d₀, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      have hsnd_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      change arrowVertexOfEdge ef.edge =
        ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌)
          (arrowVertexOfEdge f_A)
      rw [hsnd_phi]
      unfold arrowVertexOfEdge
      change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm ef.edge)) =
        SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom)
      congr 1
      apply MonoidalClosed.uncurry_injective
      unfold MonoidalClosed.curry'
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U ⟨u, _⟩
      change (SSet.yonedaEquiv.symm ef.edge).app U u =
        ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u)
      have hef_eq : SSet.yonedaEquiv.symm ef.edge = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hef_eq]; rfl
  exact ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩

/-- **Unconditional right-roof 2-simplex factorization for `directDGHomotopyCoherentNerveQCat`**:
every `arrowVertexBaseChangeEdgeMarking (δ 0)`-marked edge `e_B` (over `e0` in `Fun(Δ[0], N_dg)`)
factors via a pair of 2-simplices `(P_B, α_B)` over `(σ₁ e0, σ₀ e0)` through a pointwise
`directDGQCatEdgeMarking`-marked edge `sqA` in `Fun(Δ[1], N_dg)`. -/
theorem directDG_targetBaseChange_rightEdgeFactorization :
    ArrowVertexBaseChangeRightEdgeFactorization
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap := by
  intro e_B he_B
  let v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) := SSet.stdSimplex.δ (0 : Fin 2)
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let B := arrowVertexBaseChangeQCat v ell
  let r₁ : (ihom (Δ[0] : SSet.{1})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
  have hr₁_eq : r₁ = (ihom (Δ[0] : SSet.{1})).map ell.hom := by
    dsimp [r₁]
    rw [show internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj = 𝟙 _ by unfold internalHomPrecomp; simp]
    exact Category.comp_id _
  let pL : (ihom (Δ[1] : SSet.{1})).obj L.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    internalHomPrecomp v L.obj
  let φ := arrowVertexBaseChangeFirstMap v ell
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
  let e0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌ := (pullback.fst r₁ pL).app (op ⦋1⦌) e_B
  let e_A : A.obj _⦋1⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) e0
  have he_A_marked : directDGQCatEdgeMarking.marked e_A :=
    he_B.1 (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have heB_snd_equiv : EdgeIsEquivalence ((SSet.Edge.mk' e_B).map (pullback.snd r₁ pL)) :=
    he_B.2
  -- Step 1: Vertical equivalence σ : φ(arrowVertexOfEdge f_A) ⟶ d₁(e_B) over σ₀(d₁ e0).
  obtain ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩ :=
    exists_targetBaseChange_vertical_equiv_sec4 (B.obj.δ (1 : Fin 2) e_B)
  -- Step 2: Lift (σ, e_B) over t0 = σ₀(e0) in Fun(Δ[0], A).
  let t0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 2) e0
  have ht0_d2 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t0 =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
        (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e0) := by
    simpa [t0] using (hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_gt
      (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0)
  have ht0_d0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t0 = e0 := by
    simpa [t0] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e0
  have hσ_fst' : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t0 := by
    rw [hσ_fst, ht0_d2]
    congr 1
    exact (natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (1 : Fin 2) e_B).symm
  obtain ⟨α_B, hα_d2, hα_d0, hα_fst⟩ :=
    pullback_horn21_lift_over_sec4 r₁ pL σ e_B t0 hσ_d0 hσ_fst' ht0_d0.symm
  let τ : B.obj _⦋1⦌ := B.obj.δ (1 : Fin 3) α_B
  have hτ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) τ = e0 := by
    change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = e0
    rw [← natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (1 : Fin 3) α_B]
    rw [hα_fst]
    simpa [t0] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e0
  have hτ_d1 : B.obj.δ (1 : Fin 2) τ = φ.hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    have h1 : (pullback r₁ pL).δ (1 : Fin 2) ((pullback r₁ pL).δ (2 : Fin 3) α_B) =
        (pullback r₁ pL).δ (1 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) :=
      hom_apply_eq_sec4 ((pullback r₁ pL).δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)) α_B
    change (pullback r₁ pL).δ (1 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = _
    rw [← h1, hα_d2]
    exact hσ_d1
  have hτ_snd_equiv : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) σ := by
        rw [← hα_d2]
        exact natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (2 : Fin 3) α_B
      exact edgeIsEquivalence_of_edge_eq_local (hσ_equiv.map (pullback.snd r₁ pL)) heq.symm
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) e_B := by
        rw [← hα_d0]
        exact natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (0 : Fin 3) α_B
      exact edgeIsEquivalence_of_edge_eq_local heB_snd_equiv heq.symm
    have h1 := edgeIsEquivalence_d1_of_d2_d0_local ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) h2 h0
    have heq1 : (pullback.snd r₁ pL).app (op ⦋1⦌) τ =
        ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 3) ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) :=
      (natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (1 : Fin 3) α_B).symm
    exact edgeIsEquivalence_of_edge_eq_local h1 heq1.symm
  -- Step 3: Decompose snd(τ) as arrowSquareMap τ₀ τ₁ hτ_diag.
  obtain ⟨τ₀, τ₁, hτ_diag, hτ_eq⟩ := arrowSquareMap_of_edge ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)
  have hτ0_d2 : L.obj.δ (2 : Fin 3) τ₀ = ell.hom.app (op ⦋1⦌) f_A := by
    apply arrowVertexOfEdge_injective_sec4
    have hsrc : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 2)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = arrowVertexOfEdge (L.obj.δ (2 : Fin 3) τ₀) := by
      rw [← hτ_eq]; exact arrowSquareMap_src τ₀ τ₁ hτ_diag
    rw [← hsrc]
    have hnat := natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (1 : Fin 2) τ
    rw [hnat]
    erw [hτ_d1]
    have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
        internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
      pullback.lift_snd _ _ _
    change (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
    rw [hsnd_phi]
    unfold arrowVertexOfEdge
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
      internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom) = _
    congr 1
    apply MonoidalClosed.uncurry_injective
    unfold MonoidalClosed.curry'
    have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
      unfold internalHomPrecomp; simp
    rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    ext U ⟨u, _⟩
    change ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u) =
      (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A)).app U u
    have hsym : SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A) = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hsym]; rfl
  have hτ0_d0 : L.obj.δ (0 : Fin 3) τ₀ = ell.hom.app (op ⦋1⦌) e_A := by
    have hev1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = L.obj.δ (0 : Fin 3) τ₀ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval1 τ₀ τ₁ hτ_diag
    rw [← hev1]
    have hcond : (pullback.snd r₁ pL ≫ pL).app (op ⦋1⦌) τ = (pullback.fst r₁ pL ≫ r₁).app (op ⦋1⦌) τ :=
      hom_apply_eq_sec4 (congrArg (fun f : B.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj ↦ f.app (op ⦋1⦌))
        pullback.condition.symm) τ
    have hcond' := congrArg ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌)) hcond
    have hlhs : (pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :=
      internalHomPrecomp_delta0_comp_eval0_sec4 L.obj
    have hrhs : (r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      rw [hr₁_eq]
      exact ihom_map_comp_eval_sec4 ell.hom (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    change (pullback.snd r₁ pL ≫ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ =
      (pullback.fst r₁ pL ≫ r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ at hcond'
    rw [hlhs, hrhs] at hcond'
    change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) =
      ell.hom.app (op ⦋1⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) ((pullback.fst r₁ pL).app (op ⦋1⦌) τ)) at hcond'
    simpa [e_A, hτ_fst] using hcond'
  have hτ1_d2_equiv : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) τ₁)) := by
    have hev0 : ((SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge = L.obj.δ (2 : Fin 3) τ₁ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval0 τ₀ τ₁ hτ_diag
    exact edgeIsEquivalence_of_edge_eq_local (EdgeIsEquivalence.map hτ_snd_equiv _) hev0
  -- Step 4: Compose f_A and e_A in A via Λ[2, 1], and build sqA in Fun(Δ[1], A).
  have hfe_match : A.obj.δ (0 : Fin 2) f_A = A.obj.δ (1 : Fin 2) e_A := by
    have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
      pullback.lift_fst _ _ _
    have h1 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (1 : Fin 2) τ)) =
        A.obj.δ (0 : Fin 2) f_A := by
      rw [hτ_d1]
      change ((φ.hom ≫ pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [hfst_phi]
      change (internalHomPrecomp (SSet.stdSimplex.δ 0) A.obj ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [internalHomPrecomp_delta0_comp_eval0_sec4]
      exact arrowVertexOfEdge_eval1_sec4 f_A
    have h2 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (1 : Fin 2) τ)) =
        A.obj.δ (1 : Fin 2) e_A := by
      have hnat1 := natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (1 : Fin 2) τ
      have hnat2 := natTrans_delta_apply_sec4 (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (1 : Fin 2) e0
      erw [← hnat1, hτ_fst]
      exact hnat2.symm
    exact h1.symm.trans h2
  have hhornA_compat : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm f_A =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_A := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    exact hfe_match
  obtain ⟨σA_map, hσA_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm f_A) (SSet.yonedaEquiv.symm e_A) hhornA_compat)
  let σA : A.obj _⦋2⦌ := SSet.yonedaEquiv σA_map
  have hσA_d2 : A.obj.δ (2 : Fin 3) σA = f_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inl_desc] at hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hface, Equiv.apply_symm_apply]
  have hσA_d0 : A.obj.δ (0 : Fin 3) σA = e_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inr_desc] at hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hface, Equiv.apply_symm_apply]
  let g_A : A.obj _⦋1⦌ := A.obj.δ (1 : Fin 3) σA
  have hdiagA : A.obj.δ (1 : Fin 3) σA = A.obj.δ (1 : Fin 3) (A.obj.σ (0 : Fin 2) g_A) := by
    symm
    simpa [g_A] using hom_apply_eq_sec4 (A.obj.δ_comp_σ_succ (i := (0 : Fin 2))) g_A
  let sqA : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap σA (A.obj.σ (0 : Fin 2) g_A) hdiagA
  have hsqA_marked : (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking).marked
      (SSet.yonedaEquiv sqA) := by
    intro x
    rcases (show SSet.stdSimplex.obj₀Equiv x = (0 : Fin 2) ∨ SSet.stdSimplex.obj₀Equiv x = (1 : Fin 2) by
      generalize SSet.stdSimplex.obj₀Equiv x = k; fin_cases k <;> simp) with hx | hx
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) =
          A.obj.σ (0 : Fin 1) (A.obj.δ (1 : Fin 2) g_A) := by
        rw [arrowSquareMap_eval0]
        simpa [g_A] using hom_apply_eq_sec4 (A.obj.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) g_A
      rw [hev0]
      exact directDGQCatEdgeMarking.id_marked _
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A := by
        rw [arrowSquareMap_eval1, hσA_d0]
      rw [hev1]
      exact he_A_marked
  -- Step 5: Fill Λ[3, 1] horn in L on (F0 = σ₁(ell e_A), F2 = τ₀, F3 = ell σA).
  let F0 : L.obj _⦋2⦌ := L.obj.σ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A)
  let F2 : L.obj _⦋2⦌ := τ₀
  let F3 : L.obj _⦋2⦌ := ell.hom.app (op ⦋2⦌) σA
  have hF12 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    have hl : L.obj.δ (2 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F0] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_succ (i := (1 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    have hr : L.obj.δ (0 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A :=
      (natTrans_delta_apply_sec4 ell.hom (0 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d0)
    exact hl.trans hr.symm
  have hF13 : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F2 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    have hl : L.obj.δ (1 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F0] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_self (i := (1 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hl.trans hτ0_d0.symm
  have hF23 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F2 =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    have hr : L.obj.δ (2 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) f_A :=
      (natTrans_delta_apply_sec4 ell.hom (2 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d2)
    exact hτ0_d2.trans hr.symm
  obtain ⟨T0_map, hT0_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₃₁.desc (SSet.yonedaEquiv.symm F0) (SSet.yonedaEquiv.symm F2) (SSet.yonedaEquiv.symm F3)
      hF12 hF13 hF23)
  let T0 : L.obj _⦋3⦌ := SSet.yonedaEquiv T0_map
  have hT0_d0 : L.obj.δ (0 : Fin 4) T0 = F0 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₁.ι₀ ≫ k) hT0_ext
    have hmap : SSet.yonedaEquiv.symm F0 = SSet.stdSimplex.δ (0 : Fin 4) ≫ T0_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hmap, Equiv.apply_symm_apply]
  have hT0_d2 : L.obj.δ (2 : Fin 4) T0 = F2 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₁.ι₂ ≫ k) hT0_ext
    have hmap : SSet.yonedaEquiv.symm F2 = SSet.stdSimplex.δ (2 : Fin 4) ≫ T0_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hmap, Equiv.apply_symm_apply]
  have hT0_d3 : L.obj.δ (3 : Fin 4) T0 = F3 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₁.ι₃ ≫ k) hT0_ext
    have hmap : SSet.yonedaEquiv.symm F3 = SSet.stdSimplex.δ (3 : Fin 4) ≫ T0_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hmap, Equiv.apply_symm_apply]
  -- Step 6: Build the 3-shuffle prism arrowPrismMap T0 T1 T2 in Fun(Δ[1], L) and lift to B.
  let T1 : L.obj _⦋3⦌ := L.obj.σ (0 : Fin 3) (L.obj.δ (1 : Fin 4) T0)
  let T2 : L.obj _⦋3⦌ := L.obj.σ (0 : Fin 3) τ₁
  have hT01 : L.obj.δ (1 : Fin 4) T0 = L.obj.δ (1 : Fin 4) T1 := by
    symm
    simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_succ (i := (0 : Fin 3))) (L.obj.δ (1 : Fin 4) T0)
  have hT12 : L.obj.δ (2 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
    have hl : L.obj.δ (2 : Fin 4) T1 = L.obj.σ (0 : Fin 2) (L.obj.δ (1 : Fin 3) (L.obj.δ (1 : Fin 4) T0)) := by
      simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_gt (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide))
        (L.obj.δ (1 : Fin 4) T0)
    have hr : L.obj.δ (2 : Fin 4) T2 = L.obj.σ (0 : Fin 2) (L.obj.δ (1 : Fin 3) τ₁) := by
      simpa [T2] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_gt (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide)) τ₁
    rw [hl, hr]
    congr 1
    have hdd := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T0
    change L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T0) = L.obj.δ (1 : Fin 3) (L.obj.δ (1 : Fin 4) T0) at hdd
    rw [← hdd, hT0_d2]
    exact hτ_diag
  let prismL : (Δ[2] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowPrismMap T0 T1 T2 hT01 hT12
  let t1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (1 : Fin 2) e0
  have hprism_compat : SSet.yonedaEquiv.symm t1 ≫ r₁ = prismL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext_sec4
    apply SSet.yonedaEquiv.injective
    have hl : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm t1 ≫ r₁) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F0 := by
      rw [hr₁_eq, Category.assoc, ihom_map_comp_eval_sec4, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := hom_apply_eq_sec4 ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).naturality (SimplexCategory.σ (1 : Fin 2)).op) e0
      have hnat2 := hom_apply_eq_sec4 (ell.hom.naturality (SimplexCategory.σ (1 : Fin 2)).op) e_A
      change ell.hom.app (op ⦋2⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t1) = F0
      rw [show (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t1 = A.obj.σ (1 : Fin 2) e_A from hnat]
      exact hnat2
    have hr : SSet.yonedaEquiv ((prismL ≫ pL) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F0 := by
      rw [Category.assoc, internalHomPrecomp_delta0_comp_eval0_sec4, SSet.yonedaEquiv_comp]
      exact (arrowPrismMap_eval1 T0 T1 T2 hT01 hT12).trans hT0_d0
    exact hl.trans hr.symm
  let P_map : (Δ[2] : SSet.{1}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.yonedaEquiv.symm t1) prismL hprism_compat
  let P_B : (pullback r₁ pL) _⦋2⦌ := SSet.yonedaEquiv P_map
  have hPB_fst : (pullback.fst r₁ pL).app (op ⦋2⦌) P_B = t1 := by
    change ((pullback.fst r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = t1
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hPB_d2 : (pullback r₁ pL).δ (2 : Fin 3) P_B = φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋1⦌) := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply ihom_stdSimplexZero_hom_ext_sec4
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
      have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
        pullback.lift_fst _ _ _
      have h1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t1 = e0 := by
        simpa [t1] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e0
      rw [h1]
      have hr : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm (φ.hom.app (op ⦋1⦌)
            (SSet.yonedaEquiv sqA : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋1⦌)) ≫
          pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = e_A := by
        rw [SSet.yonedaEquiv_comp]
        erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change ((φ.hom ≫ pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        erw [hfst_phi]
        change (internalHomPrecomp (SSet.stdSimplex.δ 0) A.obj ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        rw [internalHomPrecomp_delta0_comp_eval0_sec4]
        exact (arrowSquareMap_eval1 σA (A.obj.σ (0 : Fin 2) g_A) hdiagA).trans hσA_d0
      exact hr.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowPrismMap_d2]
      have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) _) =
        (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋1⦌) (SSet.yonedaEquiv sqA)
      rw [hsnd_phi]
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp]
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp sqA ((ihom (Δ[1] : SSet.{1})).map ell.hom))
      congr 1
      have hT1_d3 : L.obj.δ (3 : Fin 4) T1 = ell.hom.app (op ⦋2⦌) (A.obj.σ (0 : Fin 2) g_A) := by
        have hl : L.obj.δ (3 : Fin 4) T1 = L.obj.σ (0 : Fin 2) (L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T0)) := by
          simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_gt (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide))
            (L.obj.δ (1 : Fin 4) T0)
        have hdd := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T0
        change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T0) at hdd
        rw [hl, ← hdd, hT0_d3]
        have hnat1 := natTrans_delta_apply_sec4 ell.hom (1 : Fin 3) σA
        have hnat2 := hom_apply_eq_sec4 (ell.hom.naturality (SimplexCategory.σ (0 : Fin 2)).op) g_A
        change L.obj.σ (0 : Fin 2) (L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA)) = _
        rw [show L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) = ell.hom.app (op ⦋1⦌) g_A from hnat1]
        exact hnat2.symm
      have hdiagL : L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) =
          L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) (A.obj.σ (0 : Fin 2) g_A)) := by
        rw [natTrans_delta_apply_sec4, natTrans_delta_apply_sec4, hdiagA]
      trans arrowSquareMap (ell.hom.app (op ⦋2⦌) σA) (ell.hom.app (op ⦋2⦌) (A.obj.σ (0 : Fin 2) g_A)) hdiagL
      · congr 1
      · exact arrowSquareMap_comp_ihom_map_sec4 ell.hom σA (A.obj.σ (0 : Fin 2) g_A) hdiagA hdiagL
  have hPB_d1 : (pullback r₁ pL).δ (1 : Fin 3) P_B = τ := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [hτ_fst]
      simpa [t1] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e0
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowPrismMap_d1, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [← hτ_eq]
      have hT2_d1 : L.obj.δ (1 : Fin 4) T2 = τ₁ := by
        simpa [T2] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_succ (i := (0 : Fin 3))) τ₁
      congr 1
      congr 1
  have hPB_d0_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (0 : Fin 3) P_B)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have hfst : (pullback.fst r₁ pL).app (op ⦋1⦌) (B.obj.δ (0 : Fin 3) P_B) =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
          (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e0) := by
      change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (0 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (0 : Fin 3) P_B, hPB_fst]
      simpa [t1] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_le
        (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
    have hdiag0 : L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T1) =
        L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T2) := by
      have h1 := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T1
      have h2 := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
      change L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T1) = L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T1) at h1
      change L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T2) at h2
      rw [← h1, ← h2, hT12]
    have hsnd : (pullback.snd r₁ pL).app (op ⦋1⦌) (B.obj.δ (0 : Fin 3) P_B) =
        SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0) := by
      change (pullback.snd r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (0 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (0 : Fin 3) P_B]
      have hP_snd : (pullback.snd r₁ pL).app (op ⦋2⦌) P_B = SSet.yonedaEquiv prismL := by
        change ((pullback.snd r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      rw [hP_snd]
      exact arrowPrismMap_d0 T0 T1 T2 hT01 hT12
    have hsnd_equiv : EdgeIsEquivalence
        ((SSet.Edge.mk' (B.obj.δ (0 : Fin 3) P_B)).map (pullback.snd r₁ pL)) := by
      have hsq_eq : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
          (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0))) := by
        apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1_sec4
        · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
            (SSet.Edge.mk' (L.obj.δ (2 : Fin 3) τ₁)).edge := by
            change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
                (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
              (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0)) =
              L.obj.δ (2 : Fin 3) τ₁
            rw [arrowSquareMap_eval0]
            have hT2_d0 : L.obj.δ (0 : Fin 4) T2 = τ₁ := by
              simpa [T2] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_self (i := (0 : Fin 3))) τ₁
            rw [hT2_d0]
          exact edgeIsEquivalence_of_edge_eq_local hτ1_d2_equiv hev0.symm
        · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge =
            (SSet.Edge.id (L.obj.δ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A))).edge := by
            change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
                (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
              (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) hdiag0)) = _
            rw [arrowSquareMap_eval1]
            have hT1_d0 : L.obj.δ (0 : Fin 4) T1 = L.obj.δ (1 : Fin 4) T0 := by
              simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_self (i := (0 : Fin 3))) (L.obj.δ (1 : Fin 4) T0)
            rw [hT1_d0]
            have hdd := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (0 : Fin 3)) (by decide)) T0
            change L.obj.δ (0 : Fin 3) (L.obj.δ (1 : Fin 4) T0) = L.obj.δ (0 : Fin 3) (L.obj.δ (0 : Fin 4) T0) at hdd
            rw [hdd, hT0_d0]
            simpa [F0] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide))
              (ell.hom.app (op ⦋1⦌) e_A)
          exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) hev1.symm
      exact edgeIsEquivalence_of_edge_eq_local hsq_eq hsnd.symm
    exact pullback_vertical_edge_isEquivalence r₁ pL (B.obj.δ (0 : Fin 3) P_B)
      (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e0) hfst hsnd_equiv
  have hα_d2_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (2 : Fin 3) α_B)) :=
    edgeIsEquivalence_of_edge_eq_local hσ_equiv hα_d2.symm
  exact ⟨SSet.yonedaEquiv sqA, P_B, α_B, hsqA_marked, hPB_fst, hPB_d2, hPB_d0_equiv,
    hα_fst, hα_d2_equiv, hPB_d1.symm, hα_d0⟩

/-- **Unconditional left-roof 2-simplex factorization for `directDGHomotopyCoherentNerveQCat`**:
every `arrowVertexBaseChangeEdgeMarking (δ 1)`-marked edge `e_B` (over `e0` in `Fun(Δ[0], N_dg)`)
factors via a pair of 2-simplices `(P_B, α_B)` over `(σ₀ e0, σ₁ e0)` through a pointwise
`directDGQCatEdgeMarking`-marked edge `sqA` in `Fun(Δ[1], N_dg)`. -/
theorem directDG_sourceBaseChange_leftEdgeFactorization :
    ArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap := by
  intro e_B he_B
  let v : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) := SSet.stdSimplex.δ (1 : Fin 2)
  let A := directDGHomotopyCoherentNerveQCat
  let L := directDGEquivalenceForcingQCat
  let ell := directDGCoherentNerveToLocalizedQCatMap
  let B := arrowVertexBaseChangeQCat v ell
  let r₁ : (ihom (Δ[0] : SSet.{1})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    (ihom (Δ[0] : SSet.{1})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj
  have hr₁_eq : r₁ = (ihom (Δ[0] : SSet.{1})).map ell.hom := by
    dsimp [r₁]
    rw [show internalHomPrecomp (𝟙 (Δ[0] : SSet.{1})) L.obj = 𝟙 _ by unfold internalHomPrecomp; simp]
    exact Category.comp_id _
  let pL : (ihom (Δ[1] : SSet.{1})).obj L.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj :=
    internalHomPrecomp v L.obj
  let φ := arrowVertexBaseChangeFirstMap v ell
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
  let e0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋1⦌ := (pullback.fst r₁ pL).app (op ⦋1⦌) e_B
  let e_A : A.obj _⦋1⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) e0
  have he_A_marked : directDGQCatEdgeMarking.marked e_A :=
    he_B.1 (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have heB_snd_equiv : EdgeIsEquivalence ((SSet.Edge.mk' e_B).map (pullback.snd r₁ pL)) :=
    he_B.2
  -- Step 1: Vertical equivalence σ : d₀(e_B) ⟶ φ(arrowVertexOfEdge f_A) over σ₀(d₀ e0).
  obtain ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩ :=
    exists_sourceBaseChange_vertical_equiv_sec4 (B.obj.δ (0 : Fin 2) e_B)
  -- Step 2: Lift (e_B, σ) over t1 = σ₁(e0) in Fun(Δ[0], A).
  let t1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (1 : Fin 2) e0
  have ht1_d2 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (2 : Fin 3) t1 = e0 := by
    simpa [t1] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e0
  have ht1_d0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t1 =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
        (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 2) e0) := by
    simpa [t1] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_le
      (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
  have hσ_fst' : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t1 := by
    rw [hσ_fst, ht1_d0]
    congr 1
    exact (natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (0 : Fin 2) e_B).symm
  obtain ⟨α_B, hα_d2, hα_d0, hα_fst⟩ :=
    pullback_horn21_lift_over_sec4 r₁ pL e_B σ t1 hσ_d1.symm ht1_d2.symm hσ_fst'
  let τ : B.obj _⦋1⦌ := B.obj.δ (1 : Fin 3) α_B
  have hτ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) τ = e0 := by
    change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = e0
    rw [← natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (1 : Fin 3) α_B]
    rw [hα_fst]
    simpa [t1] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e0
  have hτ_d0 : B.obj.δ (0 : Fin 2) τ = φ.hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    have h0 : (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) =
        (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (0 : Fin 3) α_B) :=
      hom_apply_eq_sec4 ((pullback r₁ pL).δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) α_B
    change (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = _
    rw [h0, hα_d0]
    exact hσ_d0
  have hτ_snd_equiv : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (2 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) e_B := by
        rw [← hα_d2]
        exact natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (2 : Fin 3) α_B
      exact edgeIsEquivalence_of_edge_eq_local heB_snd_equiv heq.symm
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) σ := by
        rw [← hα_d0]
        exact natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (0 : Fin 3) α_B
      exact edgeIsEquivalence_of_edge_eq_local (hσ_equiv.map (pullback.snd r₁ pL)) heq.symm
    have h1 := edgeIsEquivalence_d1_of_d2_d0_local ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) h2 h0
    have heq1 : (pullback.snd r₁ pL).app (op ⦋1⦌) τ =
        ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (1 : Fin 3) ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) :=
      (natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (1 : Fin 3) α_B).symm
    exact edgeIsEquivalence_of_edge_eq_local h1 heq1.symm
  -- Step 3: Decompose snd(τ) as arrowSquareMap τ₀ τ₁ hτ_diag.
  obtain ⟨τ₀, τ₁, hτ_diag, hτ_eq⟩ := arrowSquareMap_of_edge ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)
  have hτ1_d0 : L.obj.δ (0 : Fin 3) τ₁ = ell.hom.app (op ⦋1⦌) f_A := by
    apply arrowVertexOfEdge_injective_sec4
    have htgt : ((ihom (Δ[1] : SSet.{1})).obj L.obj).δ (0 : Fin 2)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = arrowVertexOfEdge (L.obj.δ (0 : Fin 3) τ₁) := by
      rw [← hτ_eq]; exact arrowSquareMap_tgt τ₀ τ₁ hτ_diag
    rw [← htgt]
    have hnat := natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (0 : Fin 2) τ
    rw [hnat]
    erw [hτ_d0]
    have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
        internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
      pullback.lift_snd _ _ _
    change (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
    rw [hsnd_phi]
    unfold arrowVertexOfEdge
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
      internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom) = _
    congr 1
    apply MonoidalClosed.uncurry_injective
    unfold MonoidalClosed.curry'
    have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
      unfold internalHomPrecomp; simp
    rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    ext U ⟨u, _⟩
    change ell.hom.app U ((SSet.yonedaEquiv.symm f_A).app U u) =
      (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A)).app U u
    have hsym : SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A) = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hsym]; rfl
  have hτ1_d2 : L.obj.δ (2 : Fin 3) τ₁ = ell.hom.app (op ⦋1⦌) e_A := by
    have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = L.obj.δ (2 : Fin 3) τ₁ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval0 τ₀ τ₁ hτ_diag
    rw [← hev0]
    have hcond : (pullback.snd r₁ pL ≫ pL).app (op ⦋1⦌) τ = (pullback.fst r₁ pL ≫ r₁).app (op ⦋1⦌) τ :=
      hom_apply_eq_sec4 (congrArg (fun f : B.obj ⟶ (ihom (Δ[0] : SSet.{1})).obj L.obj ↦ f.app (op ⦋1⦌))
        pullback.condition.symm) τ
    have hcond' := congrArg ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌)) hcond
    have hlhs : (pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
      internalHomPrecomp_delta1_comp_eval0_sec4 L.obj
    have hrhs : (r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      rw [hr₁_eq]
      exact ihom_map_comp_eval_sec4 ell.hom (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    change (pullback.snd r₁ pL ≫ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ =
      (pullback.fst r₁ pL ≫ r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ at hcond'
    rw [hlhs, hrhs] at hcond'
    change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) =
      ell.hom.app (op ⦋1⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) ((pullback.fst r₁ pL).app (op ⦋1⦌) τ)) at hcond'
    simpa [e_A, hτ_fst] using hcond'
  have hτ0_d0_equiv : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) τ₀)) := by
    have hev1 : ((SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge = L.obj.δ (0 : Fin 3) τ₀ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval1 τ₀ τ₁ hτ_diag
    exact edgeIsEquivalence_of_edge_eq_local (EdgeIsEquivalence.map hτ_snd_equiv _) hev1
  -- Step 4: Compose e_A and f_A in A via Λ[2, 1], and build sqA in Fun(Δ[1], A).
  have hef_match : A.obj.δ (0 : Fin 2) e_A = A.obj.δ (1 : Fin 2) f_A := by
    have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
      pullback.lift_fst _ _ _
    have h1 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (0 : Fin 2) τ)) =
        A.obj.δ (1 : Fin 2) f_A := by
      rw [hτ_d0]
      change ((φ.hom ≫ pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [hfst_phi]
      change (internalHomPrecomp (SSet.stdSimplex.δ 1) A.obj ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [internalHomPrecomp_delta1_comp_eval0_sec4]
      exact arrowVertexOfEdge_eval0_sec4 f_A
    have h2 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (0 : Fin 2) τ)) =
        A.obj.δ (0 : Fin 2) e_A := by
      have hnat1 := natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (0 : Fin 2) τ
      have hnat2 := natTrans_delta_apply_sec4 (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (0 : Fin 2) e0
      erw [← hnat1, hτ_fst]
      exact hnat2.symm
    exact h2.symm.trans h1
  have hhornA_compat : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_A =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f_A := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    exact hef_match
  obtain ⟨σA_map, hσA_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm e_A) (SSet.yonedaEquiv.symm f_A) hhornA_compat)
  let σA : A.obj _⦋2⦌ := SSet.yonedaEquiv σA_map
  have hσA_d2 : A.obj.δ (2 : Fin 3) σA = e_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inl_desc] at hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hface, Equiv.apply_symm_apply]
  have hσA_d0 : A.obj.δ (0 : Fin 3) σA = f_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{1} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inr_desc] at hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hface, Equiv.apply_symm_apply]
  let g_A : A.obj _⦋1⦌ := A.obj.δ (1 : Fin 3) σA
  have hdiagA : A.obj.δ (1 : Fin 3) (A.obj.σ (1 : Fin 2) g_A) = A.obj.δ (1 : Fin 3) σA := by
    simpa [g_A] using hom_apply_eq_sec4 (A.obj.δ_comp_σ_self (i := (1 : Fin 2))) g_A
  let sqA : (Δ[1] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj A.obj :=
    arrowSquareMap (A.obj.σ (1 : Fin 2) g_A) σA hdiagA
  have hsqA_marked : (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking).marked
      (SSet.yonedaEquiv sqA) := by
    intro x
    rcases (show SSet.stdSimplex.obj₀Equiv x = (0 : Fin 2) ∨ SSet.stdSimplex.obj₀Equiv x = (1 : Fin 2) by
      generalize SSet.stdSimplex.obj₀Equiv x = k; fin_cases k <;> simp) with hx | hx
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A := by
        rw [arrowSquareMap_eval0, hσA_d2]
      rw [hev0]
      exact he_A_marked
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) =
          A.obj.σ (0 : Fin 1) (A.obj.δ (0 : Fin 2) g_A) := by
        rw [arrowSquareMap_eval1]
        simpa [g_A] using hom_apply_eq_sec4 (A.obj.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) g_A
      rw [hev1]
      exact directDGQCatEdgeMarking.id_marked _
  -- Step 5: Fill Λ[3, 2] horn in L on (F0 = ell σA, F1 = τ₁, F3 = σ₀(ell e_A)).
  let F0 : L.obj _⦋2⦌ := ell.hom.app (op ⦋2⦌) σA
  let F1 : L.obj _⦋2⦌ := τ₁
  let F3 : L.obj _⦋2⦌ := L.obj.σ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A)
  have hF02 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F1 =
      SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    have hr : L.obj.δ (1 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F3] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_succ (i := (0 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hτ1_d2.trans hr.symm
  have hF12 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    have hl : L.obj.δ (2 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) e_A :=
      (natTrans_delta_apply_sec4 ell.hom (2 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d2)
    have hr : L.obj.δ (0 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F3] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_self (i := (0 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hl.trans hr.symm
  have hF23 : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F1 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
    have hl : L.obj.δ (0 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) f_A :=
      (natTrans_delta_apply_sec4 ell.hom (0 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d0)
    exact hl.trans hτ1_d0.symm
  obtain ⟨T2_map, hT2_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₃₂.desc (SSet.yonedaEquiv.symm F0) (SSet.yonedaEquiv.symm F1) (SSet.yonedaEquiv.symm F3)
      hF02 hF12 hF23)
  let T2 : L.obj _⦋3⦌ := SSet.yonedaEquiv T2_map
  have hT2_d0 : L.obj.δ (0 : Fin 4) T2 = F0 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₀ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F0 = SSet.stdSimplex.δ (0 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hmap, Equiv.apply_symm_apply]
  have hT2_d1 : L.obj.δ (1 : Fin 4) T2 = F1 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₁ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F1 = SSet.stdSimplex.δ (1 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hmap, Equiv.apply_symm_apply]
  have hT2_d3 : L.obj.δ (3 : Fin 4) T2 = F3 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₃ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F3 = SSet.stdSimplex.δ (3 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_sec4, ← hmap, Equiv.apply_symm_apply]
  -- Step 6: Build the 3-shuffle prism arrowPrismMap T0 T1 T2 in Fun(Δ[1], L) and lift to B.
  let T1 : L.obj _⦋3⦌ := L.obj.σ (2 : Fin 3) (L.obj.δ (2 : Fin 4) T2)
  let T0 : L.obj _⦋3⦌ := L.obj.σ (2 : Fin 3) τ₀
  have hT01 : L.obj.δ (1 : Fin 4) T0 = L.obj.δ (1 : Fin 4) T1 := by
    have hl : L.obj.δ (1 : Fin 4) T0 = L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) τ₀) := by
      simpa [T0] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_le (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide)) τ₀
    have hr : L.obj.δ (1 : Fin 4) T1 = L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T2)) := by
      simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_le (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide))
        (L.obj.δ (2 : Fin 4) T2)
    rw [hl, hr]
    congr 1
    have hdd := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
    change L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (1 : Fin 4) T2) at hdd
    rw [hdd, hT2_d1]
    exact hτ_diag
  have hT12 : L.obj.δ (2 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
    simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_self (i := (2 : Fin 3))) (L.obj.δ (2 : Fin 4) T2)
  let prismL : (Δ[2] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj L.obj :=
    arrowPrismMap T0 T1 T2 hT01 hT12
  let t0 : ((ihom (Δ[0] : SSet.{1})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 2) e0
  have hprism_compat : SSet.yonedaEquiv.symm t0 ≫ r₁ = prismL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext_sec4
    apply SSet.yonedaEquiv.injective
    have hl : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm t0 ≫ r₁) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F3 := by
      rw [hr₁_eq, Category.assoc, ihom_map_comp_eval_sec4, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := hom_apply_eq_sec4 ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).naturality (SimplexCategory.σ (0 : Fin 2)).op) e0
      have hnat2 := hom_apply_eq_sec4 (ell.hom.naturality (SimplexCategory.σ (0 : Fin 2)).op) e_A
      change ell.hom.app (op ⦋2⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t0) = F3
      rw [show (internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t0 = A.obj.σ (0 : Fin 2) e_A from hnat]
      exact hnat2
    have hr : SSet.yonedaEquiv ((prismL ≫ pL) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F3 := by
      rw [Category.assoc, internalHomPrecomp_delta1_comp_eval0_sec4, SSet.yonedaEquiv_comp]
      exact (arrowPrismMap_eval0 T0 T1 T2 hT01 hT12).trans hT2_d3
    exact hl.trans hr.symm
  let P_map : (Δ[2] : SSet.{1}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.yonedaEquiv.symm t0) prismL hprism_compat
  let P_B : (pullback r₁ pL) _⦋2⦌ := SSet.yonedaEquiv P_map
  have hPB_fst : (pullback.fst r₁ pL).app (op ⦋2⦌) P_B = t0 := by
    change ((pullback.fst r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = t0
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hPB_d0 : (pullback r₁ pL).δ (0 : Fin 3) P_B = φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋1⦌) := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply ihom_stdSimplexZero_hom_ext_sec4
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply]
      have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
        pullback.lift_fst _ _ _
      have h1 : ((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (0 : Fin 3) t0 = e0 := by
        simpa [t0] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e0
      rw [h1]
      have hr : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm (φ.hom.app (op ⦋1⦌)
            (SSet.yonedaEquiv sqA : ((ihom (Δ[1] : SSet.{1})).obj A.obj) _⦋1⦌)) ≫
          pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = e_A := by
        rw [SSet.yonedaEquiv_comp]
        erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change ((φ.hom ≫ pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        erw [hfst_phi]
        change (internalHomPrecomp (SSet.stdSimplex.δ 1) A.obj ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{1}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        rw [internalHomPrecomp_delta1_comp_eval0_sec4]
        exact (arrowSquareMap_eval0 (A.obj.σ (1 : Fin 2) g_A) σA hdiagA).trans hσA_d2
      exact hr.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowPrismMap_d0]
      have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj ≫ (ihom (Δ[1] : SSet.{1})).map ell.hom :=
        pullback.lift_snd _ _ _
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) _) =
        (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋1⦌) (SSet.yonedaEquiv sqA)
      rw [hsnd_phi]
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{1})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp]
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp sqA ((ihom (Δ[1] : SSet.{1})).map ell.hom))
      congr 1
      have hT1_d0 : L.obj.δ (0 : Fin 4) T1 = ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A) := by
        have hl : L.obj.δ (0 : Fin 4) T1 = L.obj.σ (1 : Fin 2) (L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2)) := by
          simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_le (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide))
            (L.obj.δ (2 : Fin 4) T2)
        have hdd := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
        change L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T2) at hdd
        rw [hl, hdd, hT2_d0]
        have hnat1 := natTrans_delta_apply_sec4 ell.hom (1 : Fin 3) σA
        have hnat2 := hom_apply_eq_sec4 (ell.hom.naturality (SimplexCategory.σ (1 : Fin 2)).op) g_A
        change L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA)) = _
        rw [show L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) = ell.hom.app (op ⦋1⦌) g_A from hnat1]
        exact hnat2.symm
      have hdiagL : L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A)) =
          L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) := by
        rw [natTrans_delta_apply_sec4, natTrans_delta_apply_sec4, hdiagA]
      trans arrowSquareMap (ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A)) (ell.hom.app (op ⦋2⦌) σA) hdiagL
      · congr 1
      · exact arrowSquareMap_comp_ihom_map_sec4 ell.hom (A.obj.σ (1 : Fin 2) g_A) σA hdiagA hdiagL
  have hPB_d1 : (pullback r₁ pL).δ (1 : Fin 3) P_B = τ := by
    rw [← yonedaEquiv_delta_comp_sec4]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [hτ_fst]
      simpa [t0] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e0
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_sec4, arrowPrismMap_d1, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [← hτ_eq]
      have hT0_d2 : L.obj.δ (2 : Fin 4) T0 = τ₀ := by
        simpa [T0] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_self (i := (2 : Fin 3))) τ₀
      congr 1
      congr 1
  have hPB_d2_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (2 : Fin 3) P_B)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have hfst : (pullback.fst r₁ pL).app (op ⦋1⦌) (B.obj.δ (2 : Fin 3) P_B) =
        ((ihom (Δ[0] : SSet.{1})).obj A.obj).σ (0 : Fin 1)
          (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e0) := by
      change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (2 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec4 (pullback.fst r₁ pL) (2 : Fin 3) P_B, hPB_fst]
      simpa [t0] using hom_apply_eq_sec4 (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ_comp_σ_of_gt
        (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
    have hdiag2 : L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) =
        L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T1) := by
      have h1 := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T0
      have h2 := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T1
      change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T0) at h1
      change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T1) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T1) at h2
      rw [h1, h2, hT01]
    have hsnd : (pullback.snd r₁ pL).app (op ⦋1⦌) (B.obj.δ (2 : Fin 3) P_B) =
        SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2) := by
      change (pullback.snd r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (2 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_sec4 (pullback.snd r₁ pL) (2 : Fin 3) P_B]
      have hP_snd : (pullback.snd r₁ pL).app (op ⦋2⦌) P_B = SSet.yonedaEquiv prismL := by
        change ((pullback.snd r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      rw [hP_snd]
      exact arrowPrismMap_d2 T0 T1 T2 hT01 hT12
    have hsnd_equiv : EdgeIsEquivalence
        ((SSet.Edge.mk' (B.obj.δ (2 : Fin 3) P_B)).map (pullback.snd r₁ pL)) := by
      have hsq_eq : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
          (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))) := by
        apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1_sec4
        · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
            (SSet.Edge.id (L.obj.δ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A))).edge := by
            change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
                (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
              (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2)) = _
            rw [arrowSquareMap_eval0]
            have hT1_d3 : L.obj.δ (3 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
              simpa [T1] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_succ (i := (2 : Fin 3))) (L.obj.δ (2 : Fin 4) T2)
            rw [hT1_d3]
            have hdd := hom_apply_eq_sec4 (L.obj.δ_comp_δ (i := (2 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T2
            change L.obj.δ (2 : Fin 3) (L.obj.δ (3 : Fin 4) T2) = L.obj.δ (2 : Fin 3) (L.obj.δ (2 : Fin 4) T2) at hdd
            rw [← hdd, hT2_d3]
            simpa [F3] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))
              (ell.hom.app (op ⦋1⦌) e_A)
          exact edgeIsEquivalence_of_edge_eq_local (edgeIsEquivalence_id _) hev0.symm
        · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge =
            (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) τ₀)).edge := by
            change (internalHomEvaluationAtVertex (Δ[1] : SSet.{1}) L.obj
                (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
              (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2)) =
              L.obj.δ (0 : Fin 3) τ₀
            rw [arrowSquareMap_eval1]
            have hT0_d3 : L.obj.δ (3 : Fin 4) T0 = τ₀ := by
              simpa [T0] using hom_apply_eq_sec4 (L.obj.δ_comp_σ_succ (i := (2 : Fin 3))) τ₀
            rw [hT0_d3]
          exact edgeIsEquivalence_of_edge_eq_local hτ0_d0_equiv hev1.symm
      exact edgeIsEquivalence_of_edge_eq_local hsq_eq hsnd.symm
    exact pullback_vertical_edge_isEquivalence r₁ pL (B.obj.δ (2 : Fin 3) P_B)
      (((ihom (Δ[0] : SSet.{1})).obj A.obj).δ (1 : Fin 2) e0) hfst hsnd_equiv
  have hα_d0_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (0 : Fin 3) α_B)) :=
    edgeIsEquivalence_of_edge_eq_local hσ_equiv hα_d0.symm
  exact ⟨SSet.yonedaEquiv sqA, P_B, α_B, hsqA_marked, hPB_fst, hPB_d2_equiv, hPB_d0,
    hα_fst, hα_d2, hPB_d1.symm, hα_d0_equiv⟩

/-- **Unconditional marking reflection `hReflectPb` for `PullbackCornerShape.{1}`**:
discharges `hReflectPb` with zero extra hypotheses via
`pushoutBaseChangeFirstMap_reflectsMarking_of_rightEdgeFactorization` and
`directDG_targetBaseChange_rightEdgeFactorization`. -/
theorem directDG_pullbackCorner_firstMap_reflectsMarking
    (Q : SSet.QCat.{1})
    (F : (pushoutBaseChangeQCat
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj)
    (hF : InvertsMarkedEdges (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      ((pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom ≫ F)) :
    InvertsMarkedEdges
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F :=
  pushoutBaseChangeFirstMap_reflectsMarking_of_rightEdgeFactorization
    pullbackCornerShape_isPushout.{1}
    pullbackCornerShape_vertex_surj.{1}
    directDG_targetBaseChange_rightEdgeFactorization
    Q F hF

/-- **Unconditional marking reflection `hReflectPo` for `PushoutCornerShape.{1}`**:
discharges `hReflectPo` with zero extra hypotheses via
`pushoutBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization` and
`directDG_sourceBaseChange_leftEdgeFactorization`. -/
theorem directDG_pushoutCorner_firstMap_reflectsMarking
    (Q : SSet.QCat.{1})
    (F : (pushoutBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGCoherentNerveToLocalizedQCatMap).obj ⟶ Q.obj)
    (hF : InvertsMarkedEdges (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      ((pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom ≫ F)) :
    InvertsMarkedEdges
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap) F :=
  pushoutBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization
    pushoutCornerShape_isPushout.{1}
    pushoutCornerShape_vertex_surj.{1}
    directDG_sourceBaseChange_leftEdgeFactorization
    Q F hF

/-- **`hPbFirst` discharged purely from `hVertTarget`** (no `hReflectPb`, no `hhorn`). -/
theorem directDG_pullbackCorner_firstMap_isWLocalizationEquivalence_of_verticalTarget
    (hVertTarget : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges) :=
  directDG_pullbackCorner_firstMap_isWLocalizationEquivalence_of_verticalTarget_and_reflection
    hVertTarget directDG_pullbackCorner_firstMap_reflectsMarking

/-- **`hPoFirst` discharged purely from `hVertSource`** (no `hReflectPo`, no `hhorn`). -/
theorem directDG_pushoutCorner_firstMap_isWLocalizationEquivalence_of_verticalSource
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges) :=
  directDG_pushoutCorner_firstMap_isWLocalizationEquivalence_of_verticalSource_and_reflection
    hVertSource directDG_pushoutCorner_firstMap_reflectsMarking

/-- **End-to-end `PullbackCornerShape.{1}` localization purely from `hVertTarget`**:
simultaneously discharges `hArrow`, `hPbFirst`, `hReflectPb`, and `hhorn` from the single
vertical-target localization hypothesis `hVertTarget`. -/
theorem directDG_mappingLocalization_pullbackCorner_of_verticalTarget
    (hVertTarget : MappingQuasicategoryLocalizationProperty
      (verticalTargetEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PullbackCornerShape.{1})
      (functorQCatPostcomp PullbackCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_pullbackCorner_of_arrow_and_firstMap_noHorn
    (directDG_mappingLocalization_arrow_of_targetVerticalLocalization_and_simplex_horn
      hVertTarget
      (cornerFirstStage_internalHomPrecomp_delta0_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat))
    (directDG_pullbackCorner_firstMap_isWLocalizationEquivalence_of_verticalTarget hVertTarget)

/-- **End-to-end `PushoutCornerShape.{1}` localization purely from `hVertSource`**:
simultaneously discharges `hArrow`, `hPoFirst`, `hReflectPo`, and `hhorn` from the single
vertical-source localization hypothesis `hVertSource`. -/
theorem directDG_mappingLocalization_pushoutCorner_of_verticalSource
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking PushoutCornerShape.{1})
      (functorQCatPostcomp PushoutCornerShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_pushoutCorner_of_arrow_and_firstMap_noHorn
    (directDG_mappingLocalization_arrow_of_sourceVerticalLocalization_and_simplex_horn
      hVertSource
      (cornerFirstStage_internalHomPrecomp_delta1_pullback_horn_isBicategoricalEquivalence
        directDGEquivalenceForcingQCat))
    (directDG_pushoutCorner_firstMap_isWLocalizationEquivalence_of_verticalSource hVertSource)

end DirectDGCornerReflection

end CornerFirstStageLocalization
end Infinity
end LeanLCAExactChallenge
