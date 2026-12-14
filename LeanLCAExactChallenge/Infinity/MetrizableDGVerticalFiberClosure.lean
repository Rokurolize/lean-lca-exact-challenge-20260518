import LeanLCAExactChallenge.Infinity.QCatLeftFibrationLocalization
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationFiberwiseEquiv
import LeanLCAExactChallenge.Infinity.QCatArrowBaseChangeLocalization
import LeanLCAExactChallenge.Infinity.MetrizableDGArrowLocalizationClosure
import LeanLCAExactChallenge.Infinity.MetrizableDGRightRoofBaseChange
import LeanLCAExactChallenge.Infinity.MetrizableDGCalculusOfFractions

/-!
# Vertical-Fiber Closure: `pStarProd` Isofibrations, Sections Bridge & Direct-DG Under-Slice

This module establishes two general theorems and their direct-DG applications:

1. **Section 1 (`PStarProdIsofibration`)**:
   - `pStarProdProj_hasLiftingProperty_equivalenceInterval`: for ANY `QCatIsofibration p : E ⟶ B`
     between quasicategories and any quasicategory `Q`, the dependent product projection
     `pStarProdProj p Q.obj : pStarProd p Q.obj ⟶ B` lifts against
     `equivalenceIntervalZeroInclusion : Δ[0] ↪ J`.
   - `pStarProdProj_qcatIsofibration_of_leftFibration`: **unconditional**
     `QCatIsofibration (pStarProdProj p Q.obj)` for every `LeftFibration p : E ⟶ B` over a
     quasicategory `B` and every `Q : SSet.QCat`.
   - `vfMarkedPStarProdProj_innerFibration` & `vfMarkedPStarProdProj_qcatIsofibration`:
     the fiberwise-marked full subcomplex `vfMarkedPStarProd W p Q ⊆ pStarProd p Q.obj`
     unconditionally inherits `SSet.InnerFibration` from `pStarProdProj p Q.obj`, and inherits
     `QCatIsofibration` under `J`-repleteness of the fiberwise marking.

2. **Section 2 (`PStarProdFiberAndSectionsBridge`)**:
   - Strict sections isomorphisms `vfSections_pStarProd_iso` and `vfSections_vfMarkedPStarProd_iso`
     identifying sections of `pStarProdProj` and `vfMarkedPStarProdProj` with `(ihom E).obj Q` and
     `relativeInternalHom (vfStrictVerticalEdgeMarking p W) Q`.
   - `vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence`: reduces
     `MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ` to a
     bicategorical equivalence on `pStarProd p₂ Q.obj ⟶ vfMarkedPStarProd W p₁ Q.obj` over `B`.

3. **Section 3 (`DirectDGUnderSliceClosure`)**:
   - Analyzes `vfEdgeSourceFiberToTargetPullback K` over `directDGHomotopyCoherentNerveQCat`,
     proves unconditional `QCatIsofibration` of `pStarProdProj` for both under-slice left
     fibrations, establishes the exact equivalence between under-slice localization and
     `IsWLocalizationEquivalence` of `vfEdgeSourceFiberToTargetPullback K`, and wires the
     `pStarProdMarked` sections bridge directly into
     `directDG_mappingLocalization_arrow_of_sourceVerticalLocalization_and_simplex_horn`.
-/

noncomputable section

namespace LeanLCAExactChallenge.Infinity.VerticalFiberClosure

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

universe u

/-! ## Section 1: `pStarProdProj` and `vfMarkedPStarProdProj` Isofibration Theorems -/

section PStarProdIsofibration

/-- **Unconditional `J`-lifting for dependent product projections along any `QCatIsofibration`**:
for any quasicategories `E, B`, any `QCatIsofibration p : E ⟶ B`, and any quasicategory `Q`,
the projection `pStarProdProj p Q.obj : pStarProd p Q.obj ⟶ B` has the right lifting property
against `equivalenceIntervalZeroInclusion : Δ[0] ↪ J`. -/
theorem pStarProdProj_hasLiftingProperty_equivalenceInterval
    {E B : SSet.{u}} [SSet.Quasicategory E] [SSet.Quasicategory B]
    (p : E ⟶ B) (hp : QCatIsofibration p) (Q : SSet.QCat.{u}) :
    HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (pStarProdProj p Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  constructor
  intro f g sq
  let J : SSet.{u} := CategoryTheory.nerve EquivalenceInterval.{u}
  let E' := pullback g p
  let q : E' ⟶ J := pullback.fst g p
  have hq : QCatIsofibration q :=
    qcatIsofibration_of_isPullback (IsPullback.of_hasPullback g p) hp
  have : SSet.InnerFibration q := hq.innerFibration
  have : SSet.Quasicategory E' := SSet.quasicategory_of_innerFibration q
  let i0 : (Δ[0] : SSet.{u}) ⟶ J := equivalenceIntervalZeroInclusion.{u}
  let E0 := pullback i0 q
  let q0 : E0 ⟶ (Δ[0] : SSet.{u}) := pullback.fst i0 q
  let j0 : E0 ⟶ E' := pullback.snd i0 q
  have hpb0 : IsPullback q0 j0 i0 q := IsPullback.of_hasPullback i0 q
  have hq0 : QCatIsofibration q0 := qcatIsofibration_of_isPullback hpb0 hq
  have : SSet.InnerFibration q0 := hq0.innerFibration
  have : SSet.Quasicategory E0 := SSet.quasicategory_of_innerFibration q0
  have : Mono j0 := inferInstance
  let isoPB : pullback (i0 ≫ g) p ≅ E0 :=
    { hom := pullback.lift (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ i0) (pullback.snd _ p)
          (by rw [Category.assoc]; exact pullback.condition))
        (by simp [q])
      inv := pullback.lift (pullback.fst _ q) (pullback.snd _ q ≫ pullback.snd g p)
        (by
          rw [← Category.assoc, pullback.condition, Category.assoc,
            pullback.condition, Category.assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [q, pullback.condition]
          · simp [q] }
  let fHat : E0 ⟶ Q.obj :=
    isoPB.inv ≫ pStarProdEquiv p Q.obj (i0 ≫ g) ⟨f, sq.w⟩
  have hi0_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk i0 :
        (⟨(Δ[0] : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨J, inferInstance⟩) :=
    equivalenceIntervalZeroInclusion_isBicategoricalEquivalence
  have hpb_idJ : IsPullback q (𝟙 E') (𝟙 J) q :=
    IsPullback.of_vert_isIso (CommSq.mk (by simp))
  have hj0_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk j0 : (⟨E0, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩) := by
    have h1 := isBicategoricalEquivalence_pullback_left_of_isofibration
      hpb0 hpb_idJ hq i0 (Category.comp_id _) hi0_eq
    have hlift : hpb_idJ.lift (q0 ≫ i0) j0 (by rw [Category.assoc, Category.comp_id, hpb0.w]) =
        j0 := by
      apply hpb_idJ.hom_ext
      · rw [hpb_idJ.lift_fst, hpb0.w]
      · rw [hpb_idJ.lift_snd, Category.comp_id]
    have heq : (ObjectProperty.homMk
        (hpb_idJ.lift (q0 ≫ i0) j0 (by rw [Category.assoc, Category.comp_id, hpb0.w])) :
        (⟨E0, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E', inferInstance⟩) =
      ObjectProperty.homMk j0 := by
      apply ObjectProperty.hom_ext SSet.Quasicategory; exact hlift
    exact Eq.mp (congrArg IsBicategoricalEquivalence heq) h1
  have hf_iso : QCatIsofibration (internalHomPrecomp j0 Q.obj) :=
    qcatIsofibration_functorQCatRestriction j0 Q
  have hf_eq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp j0 Q.obj) :
        internalHomQCat E' Q.obj inferInstance ⟶
          internalHomQCat E0 Q.obj inferInstance) :=
    internalHomPrecomp_isBicategoricalEquivalence hj0_eq Q
  have hsurj := surjective_vertices_of_qcatIsofibration_of_isBicategoricalEquivalence
    (internalHomPrecomp j0 Q.obj) hf_iso hf_eq
  obtain ⟨v, hv⟩ := hsurj (SSet.unitHomEquiv _ (MonoidalClosed.curry' fHat))
  let lHat : E' ⟶ Q.obj := internalHomVertexMap E' Q.obj v
  have hlHat_ext : j0 ≫ lHat = fHat := by
    rw [← internalHomVertexMap_precomp j0 v]
    change internalHomVertexMap _ Q.obj
      ((internalHomPrecomp j0 Q.obj).app (op ⦋0⦌) v) = fHat
    rw [hv, internalHomVertexMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  let lOver := (pStarProdEquiv p Q.obj g).symm lHat
  refine ⟨⟨{
    l := lOver.1
    fac_left := by
      have hsub : (⟨i0 ≫ lOver.1, by rw [Category.assoc, lOver.2]⟩ :
          { h : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q.obj //
            h ≫ pStarProdProj p Q.obj = i0 ≫ g }) = ⟨f, sq.w⟩ := by
        apply (pStarProdEquiv p Q.obj (i0 ≫ g)).injective
        rw [pStarProdEquiv_natural p Q.obj i0 rfl lOver]
        dsimp only [lOver]
        rw [Equiv.apply_symm_apply]
        have hcomp : pullback.lift (pullback.fst _ p ≫ i0) (pullback.snd _ p)
            (by rw [Category.assoc]; exact pullback.condition) =
            isoPB.hom ≫ j0 := by
          apply pullback.hom_ext <;> simp [isoPB, j0]
        rw [hcomp, Category.assoc, hlHat_ext]
        simp [fHat]
      exact congrArg Subtype.val hsub
    fac_right := lOver.2
  }⟩⟩

/-- If `p : E ⟶ B` is a `QCatIsofibration` between quasicategories and `pStarProdProj p Q.obj`
is an inner fibration, then `pStarProdProj p Q.obj` is automatically a `QCatIsofibration`. -/
theorem pStarProdProj_qcatIsofibration_of_innerFibration
    {E B : SSet.{u}} [SSet.Quasicategory E] [SSet.Quasicategory B]
    (p : E ⟶ B) (hp : QCatIsofibration p) (Q : SSet.QCat.{u})
    (hinner : SSet.InnerFibration (pStarProdProj p Q.obj)) :
    QCatIsofibration (pStarProdProj p Q.obj) :=
  ⟨hinner, pStarProdProj_hasLiftingProperty_equivalenceInterval p hp Q⟩

/-- General inner-fibration criterion for `pStarProdProj p Q.obj` along ANY morphism `p : E ⟶ B`
(not restricted to `LeftFibration`s): if every inner horn `Λ[n+2, k] ↪ Δ[n+2]` pulled back along
`pullback.fst g p` induces a bicategorical equivalence on `Fun(-, Q)`, then `pStarProdProj p Q.obj`
is an `SSet.InnerFibration`. -/
theorem pStarProdProj_innerFibration_of_simplex_horn_pullback
    {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.QCat.{u})
    (hhorn : ∀ (n : ℕ) (k : Fin (n + 3)) (_ : 0 < k) (_ : k < Fin.last (n + 2))
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj) :
          internalHomQCat (pullback g p) Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p))
              Q.obj inferInstance)) :
    SSet.InnerFibration (pStarProdProj p Q.obj) := by
  have : SSet.Quasicategory Q.obj := Q.property
  refine ⟨fun {X Y} m hm ↦ ?_⟩
  cases hm with
  | @intro n k hk0 hkn =>
  constructor
  intro f g sq
  let E' := pullback g p
  let q : E' ⟶ (Δ[n + 2] : SSet.{u}) := pullback.fst g p
  have : Mono (pullback.snd (SSet.horn (n + 2) k).ι q) := inferInstance
  let isoPB : pullback ((SSet.horn (n + 2) k).ι ≫ g) p ≅ pullback (SSet.horn (n + 2) k).ι q :=
    { hom := pullback.lift (pullback.fst _ p)
        (pullback.lift (pullback.fst _ p ≫ (SSet.horn (n + 2) k).ι) (pullback.snd _ p)
          (by rw [Category.assoc]; exact pullback.condition))
        (by simp [q])
      inv := pullback.lift (pullback.fst _ q) (pullback.snd _ q ≫ pullback.snd g p)
        (by
          rw [← Category.assoc, pullback.condition, Category.assoc,
            pullback.condition, Category.assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [q, pullback.condition]
          · simp [q] }
  let fHat : pullback (SSet.horn (n + 2) k).ι q ⟶ Q.obj :=
    isoPB.inv ≫ pStarProdEquiv p Q.obj ((SSet.horn (n + 2) k).ι ≫ g) ⟨f, sq.w⟩
  have hf_iso : QCatIsofibration (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) :=
    qcatIsofibration_functorQCatRestriction (pullback.snd (SSet.horn (n + 2) k).ι q) Q
  have hf_eq := hhorn n k hk0 hkn g
  have hsurj := surjective_vertices_of_qcatIsofibration_of_isBicategoricalEquivalence
    (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj) hf_iso hf_eq
  obtain ⟨v, hv⟩ := hsurj (SSet.unitHomEquiv _ (MonoidalClosed.curry' fHat))
  let lHat : E' ⟶ Q.obj := internalHomVertexMap E' Q.obj v
  have hlHat_ext : pullback.snd (SSet.horn (n + 2) k).ι q ≫ lHat = fHat := by
    rw [← internalHomVertexMap_precomp (pullback.snd (SSet.horn (n + 2) k).ι q) v]
    change internalHomVertexMap _ Q.obj
      ((internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι q) Q.obj).app (op ⦋0⦌) v) = fHat
    rw [hv, internalHomVertexMap, Equiv.symm_apply_apply, MonoidalClosed.uncurry'_curry']
  let lOver := (pStarProdEquiv p Q.obj g).symm lHat
  refine ⟨⟨{
    l := lOver.1
    fac_left := by
      have hsub : (⟨(SSet.horn (n + 2) k).ι ≫ lOver.1,
          by rw [Category.assoc, lOver.2]⟩ :
          { h : (Λ[n + 2, k] : SSet.{u}) ⟶ pStarProd p Q.obj //
            h ≫ pStarProdProj p Q.obj = (SSet.horn (n + 2) k).ι ≫ g }) = ⟨f, sq.w⟩ := by
        apply (pStarProdEquiv p Q.obj ((SSet.horn (n + 2) k).ι ≫ g)).injective
        rw [pStarProdEquiv_natural p Q.obj (SSet.horn (n + 2) k).ι rfl lOver]
        dsimp only [lOver]
        rw [Equiv.apply_symm_apply]
        have hcomp : pullback.lift (pullback.fst _ p ≫ (SSet.horn (n + 2) k).ι) (pullback.snd _ p)
            (by rw [Category.assoc]; exact pullback.condition) =
            isoPB.hom ≫ pullback.snd (SSet.horn (n + 2) k).ι q := by
          apply pullback.hom_ext <;> simp [isoPB]
        rw [hcomp, Category.assoc, hlHat_ext]
        simp [fHat]
      exact congrArg Subtype.val hsub
    fac_right := lOver.2
  }⟩⟩

/-- Combined `QCatIsofibration` theorem for `pStarProdProj p Q.obj` along any `QCatIsofibration`
satisfying simplex inner-horn pullback stability. -/
theorem pStarProdProj_qcatIsofibration_of_simplex_horn_pullback
    {E B : SSet.{u}} [SSet.Quasicategory E] [SSet.Quasicategory B]
    (p : E ⟶ B) (hp : QCatIsofibration p) (Q : SSet.QCat.{u})
    (hhorn : ∀ (n : ℕ) (k : Fin (n + 3)) (_ : 0 < k) (_ : k < Fin.last (n + 2))
      (g : (Δ[n + 2] : SSet.{u}) ⟶ B),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj) :
          internalHomQCat (pullback g p) Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p))
              Q.obj inferInstance)) :
    QCatIsofibration (pStarProdProj p Q.obj) :=
  pStarProdProj_qcatIsofibration_of_innerFibration p hp Q
    (pStarProdProj_innerFibration_of_simplex_horn_pullback p Q hhorn)

/-- **Unconditional `QCatIsofibration` for dependent products along any `LeftFibration`**:
for every `LeftFibration p : E ⟶ B` over a quasicategory `B` and every quasicategory `Q`,
`pStarProdProj p Q.obj : pStarProd p Q.obj ⟶ B` is a `QCatIsofibration`. -/
theorem pStarProdProj_qcatIsofibration_of_leftFibration
    {E B : SSet.{u}} [SSet.Quasicategory B]
    (p : E ⟶ B) [LeftFibration p] (Q : SSet.QCat.{u}) :
    QCatIsofibration (pStarProdProj p Q.obj) := by
  have : SSet.Quasicategory E := quasicategory_of_leftFibration p
  exact pStarProdProj_qcatIsofibration_of_innerFibration p
    (qcatIsofibration_of_leftFibration p) Q (pStarProdProj_innerFibration p Q)

/-- The fiberwise-marked full subcomplex of `pStarProd p Q`: spanned by vertices
`⟨b, φ : E_b ⟶ Q⟩` whose fiber map `φ` inverts the pulled-back `W`-marking on the fiber `E_b`. -/
def vfMarkedPStarProd {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u}) :
    (pStarProd p Q).Subcomplex :=
  fullSubcomplexOnVertices (pStarProd p Q) fun v ↦
    InvertsMarkedEdges (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm v.1) p) W) v.2

/-- The canonical projection `vfMarkedPStarProd W p Q ⟶ B`. -/
def vfMarkedPStarProdProj {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u}) :
    (vfMarkedPStarProd W p Q : SSet.{u}) ⟶ B :=
  (vfMarkedPStarProd W p Q).ι ≫ pStarProdProj p Q

/-- **Unconditional inner-fibration inheritance for `vfMarkedPStarProdProj`**:
because `vfMarkedPStarProd W p Q` is a full subcomplex on vertices of `pStarProd p Q` and every
vertex of `Δ[n+2]` lies in every inner horn `Λ[n+2, k]`, `vfMarkedPStarProdProj W p Q` inherits
`SSet.InnerFibration` from `pStarProdProj p Q`. -/
theorem vfMarkedPStarProdProj_innerFibration
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u})
    (hinner : SSet.InnerFibration (pStarProdProj p Q)) :
    SSet.InnerFibration (vfMarkedPStarProdProj W p Q) := by
  refine ⟨fun {X Y} m hm ↦ ?_⟩
  have : HasLiftingProperty m (pStarProdProj p Q) := hinner.1 m hm
  cases hm with
  | @intro n k hk0 hkn =>
  constructor
  intro f g sq
  have sqAmb : CommSq (f ≫ (vfMarkedPStarProd W p Q).ι) (SSet.horn (n + 2) k).ι
      (pStarProdProj p Q) g := ⟨by rw [Category.assoc]; exact sq.w⟩
  let lAmb : (Δ[n + 2] : SSet.{u}) ⟶ pStarProd p Q := sqAmb.lift
  have hRange : SSet.Subcomplex.range lAmb ≤ vfMarkedPStarProd W p Q := by
    rintro U _ ⟨s, rfl⟩ j
    let vertex : (Λ[n + 2, k] : SSet.{u}).obj (op ⦋0⦌) :=
      ⟨(Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop j).op s,
        by rw [SSet.horn_obj_zero n k]; trivial⟩
    have hp : InvertsMarkedEdges
        (pullbackEdgeMarkingAlong
          (pullback.snd (SSet.yonedaEquiv.symm ((f.app (op ⦋0⦌) vertex).val.1)) p) W)
        (f.app (op ⦋0⦌) vertex).val.2 :=
      (mem_fullSubcomplexOnVertices_zero_iff _ _ _).1 (f.app (op ⦋0⦌) vertex).property
    have hvertex := congrArg (fun h ↦ h.app (op ⦋0⦌) vertex) sqAmb.fac_left
    rw [← NatTrans.naturality_apply lAmb (SimplexCategory.const ⦋0⦌ U.unop j).op s]
    change InvertsMarkedEdges _ (lAmb.app (op ⦋0⦌) vertex.val).2
    have hval : lAmb.app (op ⦋0⦌) vertex.val = (f.app (op ⦋0⦌) vertex).val := hvertex
    rw [hval]
    exact hp
  refine ⟨⟨{
    l := SSet.Subcomplex.lift lAmb hRange
    fac_left := by
      apply (cancel_mono (vfMarkedPStarProd W p Q).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      exact sqAmb.fac_left
    fac_right := by
      rw [vfMarkedPStarProdProj, ← Category.assoc, SSet.Subcomplex.lift_ι]
      exact sqAmb.fac_right
  }⟩⟩

/-- `J`-repleteness of a fiberwise marking `(p, W)` for target `Q`: any map `l : J ⟶ pStarProd p Q`
whose vertex at `0 ∈ J` lies in `vfMarkedPStarProd W p Q` has all vertices in
`vfMarkedPStarProd W p Q`. -/
def IsJRepleteFiberwiseMarking {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u}) :
    Prop :=
  ∀ (l : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ pStarProd p Q),
    l.app (op ⦋0⦌) (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ∈
      (vfMarkedPStarProd W p Q).obj (op ⦋0⦌) →
    ∀ (x : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌),
      l.app (op ⦋0⦌) x ∈ (vfMarkedPStarProd W p Q).obj (op ⦋0⦌)

/-- Under `IsJRepleteFiberwiseMarking W p Q`, `vfMarkedPStarProdProj W p Q` inherits
`HasLiftingProperty equivalenceIntervalZeroInclusion` from `pStarProdProj p Q`. -/
theorem vfMarkedPStarProdProj_hasLiftingProperty_equivalenceInterval
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u})
    (hlift : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (pStarProdProj p Q))
    (hrep : IsJRepleteFiberwiseMarking W p Q) :
    HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (vfMarkedPStarProdProj W p Q) := by
  constructor
  intro f g sq
  have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (pStarProdProj p Q) := hlift
  have sqAmb : CommSq (f ≫ (vfMarkedPStarProd W p Q).ι) equivalenceIntervalZeroInclusion.{u}
      (pStarProdProj p Q) g := ⟨by rw [Category.assoc]; exact sq.w⟩
  let lAmb : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ pStarProd p Q := sqAmb.lift
  have h0mem : lAmb.app (op ⦋0⦌) (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ∈
      (vfMarkedPStarProd W p Q).obj (op ⦋0⦌) := by
    have hfac := congrArg
      (fun h ↦ h.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) sqAmb.fac_left
    change lAmb.app (op ⦋0⦌) (equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
      (f.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).val at hfac
    rw [hfac]
    exact (f.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).property
  have hRange : SSet.Subcomplex.range lAmb ≤ vfMarkedPStarProd W p Q := by
    rintro U _ ⟨s, rfl⟩ j
    rw [← NatTrans.naturality_apply lAmb (SimplexCategory.const ⦋0⦌ U.unop j).op s]
    exact (mem_fullSubcomplexOnVertices_zero_iff _ _ _).1
      (hrep lAmb h0mem ((CategoryTheory.nerve EquivalenceInterval.{u}).map
        (SimplexCategory.const ⦋0⦌ U.unop j).op s))
  refine ⟨⟨{
    l := SSet.Subcomplex.lift lAmb hRange
    fac_left := by
      apply (cancel_mono (vfMarkedPStarProd W p Q).ι).1
      rw [Category.assoc, SSet.Subcomplex.lift_ι]
      exact sqAmb.fac_left
    fac_right := by
      rw [vfMarkedPStarProdProj, ← Category.assoc, SSet.Subcomplex.lift_ι]
      exact sqAmb.fac_right
  }⟩⟩

/-- Combined `QCatIsofibration` theorem for `vfMarkedPStarProdProj W p Q`. -/
theorem vfMarkedPStarProdProj_qcatIsofibration
    {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B) (Q : SSet.{u})
    (hiso : QCatIsofibration (pStarProdProj p Q))
    (hrep : IsJRepleteFiberwiseMarking W p Q) :
    QCatIsofibration (vfMarkedPStarProdProj W p Q) :=
  ⟨vfMarkedPStarProdProj_innerFibration W p Q hiso.innerFibration,
   vfMarkedPStarProdProj_hasLiftingProperty_equivalenceInterval W p Q hiso.liftEquivInterval hrep⟩

/-- `QCatIsofibration` for `vfMarkedPStarProdProj W p Q.obj` along any `LeftFibration` with
`J`-replete fiberwise marking. -/
theorem vfMarkedPStarProdProj_qcatIsofibration_of_leftFibration
    {E B : SSet.{u}} [SSet.Quasicategory B]
    (W : EdgeMarking E) (p : E ⟶ B) [LeftFibration p] (Q : SSet.QCat.{u})
    (hrep : IsJRepleteFiberwiseMarking W p Q.obj) :
    QCatIsofibration (vfMarkedPStarProdProj W p Q.obj) :=
  vfMarkedPStarProdProj_qcatIsofibration W p Q.obj
    (pStarProdProj_qcatIsofibration_of_leftFibration p Q) hrep

end PStarProdIsofibration

/-! ## Section 2: Strict Sections Isomorphisms & Localization Bridge -/

section PStarProdFiberAndSectionsBridge

/-- The strict vertical edge marking on `E` over `p : E ⟶ B`: an edge `e : E _⦋1⦌` is marked iff
its image under `p` is degenerate (`∃ b : B _⦋0⦌, p(e) = B.σ 0 b`) and `W.marked e`. -/
def vfStrictVerticalEdgeMarking {E B : SSet.{u}} (p : E ⟶ B) (W : EdgeMarking E) :
    EdgeMarking E where
  marked e := (∃ b : B _⦋0⦌, p.app (op ⦋1⦌) e = B.σ (0 : Fin 1) b) ∧ W.marked e
  id_marked v := by
    refine ⟨⟨p.app (op ⦋0⦌) v, ?_⟩, W.id_marked v⟩
    exact NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op v

/-- The vertex of `(ihom B).obj B` corresponding to `𝟙 B`. -/
def vfSectionsIdVertex (B : SSet.{u}) : ((ihom B).obj B) _⦋0⦌ :=
  SSet.unitHomEquiv ((ihom B).obj B) (MonoidalClosed.curry' (𝟙 B))

/-- The simplicial set of sections of `q : X ⟶ B`, defined as the fiber of
`(ihom B).map q : (ihom B).obj X ⟶ (ihom B).obj B` over `𝟙 B`. -/
abbrev vfSections {X B : SSet.{u}} (q : X ⟶ B) : SSet.{u} :=
  pullback (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q)

/-- Functoriality of `vfSections` for morphisms `f : X ⟶ Y` over `B`. -/
def vfSectionsMap {X Y B : SSet.{u}} {q₁ : X ⟶ B} {q₂ : Y ⟶ B}
    (f : X ⟶ Y) (hf : f ≫ q₂ = q₁) :
    vfSections q₁ ⟶ vfSections q₂ :=
  pullback.lift
    (pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q₁))
    (pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q₁) ≫
      (ihom B).map f)
    (by
      rw [Category.assoc, ← Functor.map_comp, hf, pullback.condition])

/-- Helper: `pullback (fst : B ⊗ K ⟶ B) p ≅ E ⊗ K` via `fst` and `p`. -/
def vfPullbackFstIsoTensor {K E B : SSet.{u}} (p : E ⟶ B) :
    pullback (CartesianMonoidalCategory.fst B K) p ≅ E ⊗ K where
  hom := CartesianMonoidalCategory.lift
    (pullback.snd (CartesianMonoidalCategory.fst B K) p)
    (pullback.fst (CartesianMonoidalCategory.fst B K) p ≫ CartesianMonoidalCategory.snd B K)
  inv := pullback.lift
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst E K ≫ p)
      (CartesianMonoidalCategory.snd E K))
    (CartesianMonoidalCategory.fst E K)
    (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [pullback.condition]
    · simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma endpointVertex_vfSectionsIdVertex_uncurry {B K : SSet.{u}} :
    MonoidalClosed.uncurry
      (SSet.stdSimplex.isTerminalObj₀.from K ≫
        endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) =
    CartesianMonoidalCategory.fst B K := by
  have hconst : endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B) =
      CartesianMonoidalCategory.isTerminalTensorUnit.from (Δ[0] : SSet.{u}) ≫
        MonoidalClosed.curry' (𝟙 B) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have hu : (SSet.unitHomEquiv ((ihom B).obj B)).symm (vfSectionsIdVertex B) =
        MonoidalClosed.curry' (𝟙 B) := Equiv.symm_apply_apply _ _
    rw [← hu]
    rfl
  apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; rintro ⟨b, k⟩
  change (MonoidalClosed.uncurry
    (SSet.stdSimplex.isTerminalObj₀.from K ≫
      endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))).app V (b, k) = b
  rw [hconst, ← Category.assoc, MonoidalClosed.uncurry_natural_left]
  rfl

/-- Pointwise equivalence between `Δ[n] ⟶ vfSections q` and maps `B ⊗ Δ[n] ⟶ X` over `B`. -/
private def vfSectionsSimplexEquiv {X B : SSet.{u}} (q : X ⟶ B) (U : SimplexCategoryᵒᵖ) :
    (vfSections q).obj U ≃
      { h : B ⊗ SSet.stdSimplex.obj U.unop ⟶ X //
        h ≫ q = CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj U.unop) } where
  toFun s :=
    let g : SSet.stdSimplex.obj U.unop ⟶ (ihom B).obj X :=
      SSet.yonedaEquiv.symm
        ((pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
          ((ihom B).map q)).app U s)
    let h : B ⊗ SSet.stdSimplex.obj U.unop ⟶ X := MonoidalClosed.uncurry g
    ⟨h, by
      have hcond := congrArg (SSet.yonedaEquiv.symm)
        (congrFun (congrArg (fun t ↦ t.app U)
          (pullback.condition (f := endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
            (g := (ihom B).map q))) s)
      have hleft : SSet.yonedaEquiv.symm
          ((endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)).app U
            ((pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
              ((ihom B).map q)).app U s)) =
          SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop) ≫
            endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        change (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)).app U
            ((pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
              ((ihom B).map q)).app U s) =
          (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)).app U
            ((SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop)).app U
              (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
        congr 1
        exact Subsingleton.elim _ _
      have hright : SSet.yonedaEquiv.symm (((ihom B).map q).app U
          ((pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
            ((ihom B).map q)).app U s)) = g ≫ (ihom B).map q := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
        dsimp only [g]
        rw [Equiv.apply_symm_apply]
      have hcomp : g ≫ (ihom B).map q =
          SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop) ≫
            endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B) := by
        dsimp only [NatTrans.comp_app, TypeCat.ofHom_apply, types_comp_apply] at hcond
        rw [← hright, ← hleft, hcond]
      have hunc := congrArg MonoidalClosed.uncurry hcomp
      rw [MonoidalClosed.uncurry_natural_right, endpointVertex_vfSectionsIdVertex_uncurry] at hunc
      exact hunc⟩
  invFun h :=
    let g : SSet.stdSimplex.obj U.unop ⟶ (ihom B).obj X := MonoidalClosed.curry h.1
    SSet.yonedaEquiv (pullback.lift
      (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop))
      g
      (by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, h.2,
          endpointVertex_vfSectionsIdVertex_uncurry]))
  left_inv s := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [pullback.lift_snd, MonoidalClosed.curry_uncurry]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  right_inv h := by
    apply Subtype.ext
    have hw : SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop) ≫
        endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B) =
        MonoidalClosed.curry h.1 ≫ (ihom B).map q := by
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, h.2,
        endpointVertex_vfSectionsIdVertex_uncurry]
    have hsnd : (pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
        ((ihom B).map q)).app U
        (SSet.yonedaEquiv (pullback.lift
          (SSet.stdSimplex.isTerminalObj₀.from (SSet.stdSimplex.obj U.unop))
          (MonoidalClosed.curry h.1) hw)) =
        SSet.yonedaEquiv (MonoidalClosed.curry h.1) := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
    exact (congrArg (fun x ↦ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)) hsnd).trans
      (by rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry])

private lemma vfYonedaEquiv_symm_map {X : SSet.{u}} {U V : SimplexCategoryᵒᵖ}
    (α : U ⟶ V) (x : X.obj U) :
    SSet.yonedaEquiv.symm (X.map α x) = SSet.stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm x) α
    (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj U.unop)))
  have hid : (SSet.stdSimplex.obj U.unop).map α
      (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj U.unop))) =
      SSet.yonedaEquiv (SSet.stdSimplex.map α.unop) := by
    apply SSet.stdSimplex.objEquiv.injective; ext k; rfl
  rw [hid] at hnat
  have happ : (SSet.yonedaEquiv.symm x).app U (SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj U.unop))) =
      x := by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x) = x
    exact Equiv.apply_symm_apply SSet.yonedaEquiv x
  rw [happ] at hnat
  exact hnat.symm

private lemma vfYonedaEquiv_symm_map_op {X : SSet.{u}} {U : SimplexCategoryᵒᵖ} {m : SimplexCategory}
    (f : m ⟶ U.unop) (x : X.obj U) :
    SSet.yonedaEquiv.symm (X.map f.op x) = SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm x :=
  vfYonedaEquiv_symm_map f.op x

private lemma vfSectionsSimplexEquiv_natural {X B : SSet.{u}} (q : X ⟶ B)
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) (s : (vfSections q).obj U) :
    (vfSectionsSimplexEquiv q V ((vfSections q).map α s)).1 =
      (B ◁ SSet.stdSimplex.map α.unop) ≫ (vfSectionsSimplexEquiv q U s).1 := by
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q)).app V
        ((vfSections q).map α s))) =
    (B ◁ SSet.stdSimplex.map α.unop) ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q)).app U s))
  rw [← MonoidalClosed.uncurry_natural_left]
  congr 1
  rw [← vfYonedaEquiv_symm_map]
  congr 1
  exact NatTrans.naturality_apply
    (pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q))
    α s

private lemma vfSectionsSimplexEquiv_map_comp {X Y B : SSet.{u}}
    {q₁ : X ⟶ B} {q₂ : Y ⟶ B} (ψ : X ⟶ Y) (hψ : ψ ≫ q₂ = q₁)
    (U : SimplexCategoryᵒᵖ) (s : (vfSections q₁).obj U) :
    (vfSectionsSimplexEquiv q₁ U s).1 ≫ ψ =
      (vfSectionsSimplexEquiv q₂ U ((vfSectionsMap ψ hψ).app U s)).1 := by
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q₁)).app U s)) ≫ ψ =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q₂)).app U
        ((vfSectionsMap ψ hψ).app U s)))
  rw [← MonoidalClosed.uncurry_natural_right]
  congr 1
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h := congrFun (congrArg (fun u ↦ u.app U) (pullback.lift_snd
    (pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q₁))
    (pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B)) ((ihom B).map q₁) ≫
      (ihom B).map ψ)
    (by rw [Category.assoc, ← Functor.map_comp, hψ]; exact pullback.condition))) s
  exact h.symm

private lemma vfPullbackFstIsoTensor_inv_natural {E B : SSet.{u}} (p : E ⟶ B)
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) :
    (vfPullbackFstIsoTensor p).inv ≫
      pullback.lift
        (pullback.fst (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj V.unop)) p ≫
          (B ◁ SSet.stdSimplex.map α.unop))
        (pullback.snd (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj V.unop)) p)
        (by rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]; exact pullback.condition) =
    (E ◁ SSet.stdSimplex.map α.unop) ≫ (vfPullbackFstIsoTensor p).inv := by
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [vfPullbackFstIsoTensor]
  · simp [vfPullbackFstIsoTensor]

private lemma vfPullbackFstIsoTensor_hom_natural {E B : SSet.{u}} (p : E ⟶ B)
    {U V : SimplexCategoryᵒᵖ} (α : U ⟶ V) :
    (vfPullbackFstIsoTensor p).hom ≫ (E ◁ SSet.stdSimplex.map α.unop) =
      pullback.lift
        (pullback.fst (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj V.unop)) p ≫
          (B ◁ SSet.stdSimplex.map α.unop))
        (pullback.snd (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj V.unop)) p)
        (by rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]; exact pullback.condition) ≫
      (vfPullbackFstIsoTensor p).hom := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [vfPullbackFstIsoTensor]

/-- Strict isomorphism `vfSections (pStarProdProj p Q) ≅ (ihom E).obj Q`. -/
def vfSections_pStarProd_iso {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u}) :
    vfSections (pStarProdProj p Q) ≅ (ihom E).obj Q where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun s ↦
        SSet.yonedaEquiv (MonoidalClosed.curry
          ((vfPullbackFstIsoTensor p).inv ≫
            pStarProdEquiv p Q _ (vfSectionsSimplexEquiv (pStarProdProj p Q) U s)))
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro s
        dsimp only [TypeCat.ofHom_apply, types_comp_apply]
        apply SSet.yonedaEquiv.symm.injective
        rw [vfYonedaEquiv_symm_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        have hsec : vfSectionsSimplexEquiv (pStarProdProj p Q) V
            ((vfSections (pStarProdProj p Q)).map α s) =
            ⟨(B ◁ SSet.stdSimplex.map α.unop) ≫
              (vfSectionsSimplexEquiv (pStarProdProj p Q) U s).1,
              by
                rw [Category.assoc, (vfSectionsSimplexEquiv (pStarProdProj p Q) U s).2]
                simp⟩ := by
          exact Subtype.ext (vfSectionsSimplexEquiv_natural (pStarProdProj p Q) α s)
        rw [hsec, pStarProdEquiv_natural p Q (B ◁ SSet.stdSimplex.map α.unop) (by simp),
          ← Category.assoc, vfPullbackFstIsoTensor_inv_natural p α, Category.assoc] }
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun t ↦
        (vfSectionsSimplexEquiv (pStarProdProj p Q) U).symm
          ((pStarProdEquiv p Q
            (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj U.unop))).symm
            ((vfPullbackFstIsoTensor p).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t)))
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro t
        dsimp only [TypeCat.ofHom_apply, types_comp_apply]
        apply (vfSectionsSimplexEquiv (pStarProdProj p Q) V).injective
        rw [Equiv.apply_symm_apply]
        let sU := (vfSectionsSimplexEquiv (pStarProdProj p Q) U).symm
          ((pStarProdEquiv p Q (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj U.unop))).symm
            ((vfPullbackFstIsoTensor p).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t)))
        have hsec : vfSectionsSimplexEquiv (pStarProdProj p Q) V
            ((vfSections (pStarProdProj p Q)).map α sU) =
            ⟨(B ◁ SSet.stdSimplex.map α.unop) ≫ (vfSectionsSimplexEquiv (pStarProdProj p Q) U sU).1,
              by
                rw [Category.assoc, (vfSectionsSimplexEquiv (pStarProdProj p Q) U sU).2]
                simp⟩ := by
          exact Subtype.ext (vfSectionsSimplexEquiv_natural (pStarProdProj p Q) α sU)
        change _ = vfSectionsSimplexEquiv (pStarProdProj p Q) V ((vfSections (pStarProdProj p Q)).map α sU)
        rw [hsec]
        apply (pStarProdEquiv p Q _).injective
        rw [Equiv.apply_symm_apply,
          pStarProdEquiv_natural p Q (B ◁ SSet.stdSimplex.map α.unop) (by simp)]
        have hsU : pStarProdEquiv p Q _ (vfSectionsSimplexEquiv (pStarProdProj p Q) U sU) =
            (vfPullbackFstIsoTensor p).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t) := by
          dsimp only [sU]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rw [hsU, vfYonedaEquiv_symm_map, MonoidalClosed.uncurry_natural_left,
          ← Category.assoc, vfPullbackFstIsoTensor_hom_natural p α, Category.assoc] }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    dsimp only [NatTrans.comp_app, NatTrans.id_app, TypeCat.ofHom_apply, types_comp_apply,
      types_id_apply]
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry, Iso.hom_inv_id_assoc,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
    dsimp only [NatTrans.comp_app, NatTrans.id_app, TypeCat.ofHom_apply, types_comp_apply,
      types_id_apply]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc,
      MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

/-- Natural precomposition map `pStarProd p₂ Q ⟶ pStarProd p₁ Q` over `B` induced by `φ : E₁ ⟶ E₂`
with `φ ≫ p₂ = p₁`. -/
def vfPStarProdPrecomp {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) :
    pStarProd p₂ Q ⟶ pStarProd p₁ Q :=
  ((pStarProdEquiv p₁ Q (pStarProdProj p₂ Q)).symm
    (pullback.lift (pullback.fst (pStarProdProj p₂ Q) p₁)
      (pullback.snd (pStarProdProj p₂ Q) p₁ ≫ φ)
      (by rw [Category.assoc, hφ, pullback.condition]) ≫
      pStarProdEquiv p₂ Q (pStarProdProj p₂ Q) ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩)).1

lemma vfPStarProdPrecomp_proj {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) :
    vfPStarProdPrecomp φ hφ Q ≫ pStarProdProj p₁ Q = pStarProdProj p₂ Q :=
  ((pStarProdEquiv p₁ Q (pStarProdProj p₂ Q)).symm _).2

/-- Compatibility of `vfSections_pStarProd_iso` with `vfPStarProdPrecomp` and `internalHomPrecomp`. -/
theorem vfSectionsMap_vfPStarProdPrecomp_comm
    {E₁ E₂ B : SSet.{u}} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ ≫ p₂ = p₁) (Q : SSet.{u}) :
    vfSectionsMap (vfPStarProdPrecomp φ hφ Q) (vfPStarProdPrecomp_proj φ hφ Q) ≫
      (vfSections_pStarProd_iso p₁ Q).hom =
    (vfSections_pStarProd_iso p₂ Q).hom ≫ internalHomPrecomp φ Q := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
  dsimp only [NatTrans.comp_app, TypeCat.ofHom_apply, types_comp_apply, vfSections_pStarProd_iso]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  let h₂ := vfSectionsSimplexEquiv (pStarProdProj p₂ Q) U s
  let f₂ : E₂ ⊗ SSet.stdSimplex.obj U.unop ⟶ Q :=
    (vfPullbackFstIsoTensor p₂).inv ≫ pStarProdEquiv p₂ Q _ h₂
  have hright : SSet.yonedaEquiv.symm ((internalHomPrecomp φ Q).app U
      (SSet.yonedaEquiv (MonoidalClosed.curry f₂))) =
      MonoidalClosed.curry f₂ ≫ internalHomPrecomp φ Q := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rw [hright]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry]
  have hunc : MonoidalClosed.uncurry (MonoidalClosed.curry f₂ ≫ internalHomPrecomp φ Q) =
      (φ ▷ SSet.stdSimplex.obj U.unop) ≫ f₂ := by
    apply MonoidalClosed.curry_injective
    rw [MonoidalClosed.curry_uncurry, internalHomPrecomp, MonoidalClosed.curry_pre_app]
  rw [hunc]
  have hsec1 : vfSectionsSimplexEquiv (pStarProdProj p₁ Q) U
      ((vfSectionsMap (vfPStarProdPrecomp φ hφ Q) (vfPStarProdPrecomp_proj φ hφ Q)).app U s) =
      ⟨h₂.1 ≫ vfPStarProdPrecomp φ hφ Q,
        by rw [Category.assoc, vfPStarProdPrecomp_proj, h₂.2]⟩ := by
    exact Subtype.ext (vfSectionsSimplexEquiv_map_comp
      (vfPStarProdPrecomp φ hφ Q) (vfPStarProdPrecomp_proj φ hφ Q) U s).symm
  rw [hsec1]
  let ψPre : pullback (pStarProdProj p₂ Q) p₁ ⟶ Q :=
    pullback.lift (pullback.fst (pStarProdProj p₂ Q) p₁) (pullback.snd (pStarProdProj p₂ Q) p₁ ≫ φ)
      (by rw [Category.assoc, hφ, pullback.condition]) ≫
      pStarProdEquiv p₂ Q (pStarProdProj p₂ Q) ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩
  have hnat1 := pStarProdEquiv_natural p₁ Q h₂.1 h₂.2
    ((pStarProdEquiv p₁ Q (pStarProdProj p₂ Q)).symm ψPre)
  have hnat2 := pStarProdEquiv_natural p₂ Q h₂.1 h₂.2 ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩
  change (vfPullbackFstIsoTensor p₁).inv ≫
    pStarProdEquiv p₁ Q (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj U.unop))
      ⟨h₂.1 ≫ ((pStarProdEquiv p₁ Q (pStarProdProj p₂ Q)).symm ψPre).1, _⟩ = _
  rw [hnat1, Equiv.apply_symm_apply]
  have h2eq : pStarProdEquiv p₂ Q _ h₂ =
      pullback.lift (pullback.fst _ p₂ ≫ h₂.1) (pullback.snd _ p₂)
        (by rw [Category.assoc, h₂.2, pullback.condition]) ≫
        pStarProdEquiv p₂ Q (pStarProdProj p₂ Q) ⟨𝟙 (pStarProd p₂ Q), Category.id_comp _⟩ := by
    have h2' : h₂ = ⟨h₂.1 ≫ 𝟙 (pStarProd p₂ Q), by rw [Category.comp_id]; exact h₂.2⟩ := by
      apply Subtype.ext; exact (Category.comp_id _).symm
    conv_lhs => rw [h2']
    exact hnat2
  dsimp only [f₂]
  rw [h2eq]
  have hpb : (vfPullbackFstIsoTensor p₁).inv ≫
      pullback.lift (pullback.fst _ p₁ ≫ h₂.1) (pullback.snd _ p₁)
        (by rw [Category.assoc, h₂.2, pullback.condition]) ≫
      pullback.lift (pullback.fst (pStarProdProj p₂ Q) p₁)
        (pullback.snd (pStarProdProj p₂ Q) p₁ ≫ φ)
        (by rw [Category.assoc, hφ, pullback.condition]) =
      (φ ▷ SSet.stdSimplex.obj U.unop) ≫ (vfPullbackFstIsoTensor p₂).inv ≫
        pullback.lift (pullback.fst _ p₂ ≫ h₂.1) (pullback.snd _ p₂)
          (by rw [Category.assoc, h₂.2, pullback.condition]) := by
    apply pullback.hom_ext
    · simp [vfPullbackFstIsoTensor]
      rw [← Category.assoc (φ ▷ _)]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [hφ]
    · simp [vfPullbackFstIsoTensor]
  dsimp only [ψPre]
  simp only [← Category.assoc]
  rw [Category.assoc (vfPullbackFstIsoTensor p₁).inv, hpb]
  simp only [Category.assoc]

private lemma vfEdgeIsEquivalence_of_edge_eq {Q : SSet.{u}} {a b c d : Q _⦋0⦌}
    {e₁ : SSet.Edge a b} {e₂ : SSet.Edge c d}
    (h : e₁.edge = e₂.edge) (he : EdgeIsEquivalence e₁) : EdgeIsEquivalence e₂ := by
  have ha : a = c := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hb : b = d := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst ha; subst hb
  have heq : e₁ = e₂ := by cases e₁; cases e₂; congr
  exact heq ▸ he

private lemma pStarProdEquiv_yoneda {E B : SSet.{u}} (p : E ⟶ B) (Q : SSet.{u})
    {U : SimplexCategoryᵒᵖ} (x : (pStarProd p Q).obj U) :
    pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)
      ⟨SSet.yonedaEquiv.symm x, by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        rfl⟩ = x.2 := by
  apply (pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have hpb_heq : ∀ {X Y : SSet.{u}} {f₁ f₂ : X ⟶ B} (hf : f₁ = f₂)
      {g₁ : pullback f₁ p ⟶ Y} {g₂ : pullback f₂ p ⟶ Y},
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ g₂ = g₁ → HEq g₁ g₂ := by
    intro X Y f₁ f₂ hf g₁ g₂ hg
    subst hf
    exact heq_of_eq (by simpa using hg.symm)
  have h1 : (SSet.yonedaEquiv ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1 =
      x.1 := by
    have h2 := congrArg SSet.yonedaEquiv
      ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).2
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2
  refine Sigma.ext h1.symm ?_
  refine hpb_heq (congrArg SSet.yonedaEquiv.symm h1.symm) ?_
  have heqToHom_fst : ∀ {f₁ f₂ : SSet.stdSimplex.obj U.unop ⟶ B} (hf : f₁ = f₂),
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ pullback.fst f₂ p = pullback.fst f₁ p := by
    rintro _ _ rfl; simp
  have heqToHom_snd : ∀ {f₁ f₂ : SSet.stdSimplex.obj U.unop ⟶ B} (hf : f₁ = f₂),
      eqToHom (congrArg (fun f ↦ pullback f p) hf) ≫ pullback.snd f₂ p = pullback.snd f₁ p := by
    rintro _ _ rfl; simp
  have hEq : (SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) :
      SSet.stdSimplex.obj U.unop ⟶ SSet.stdSimplex.obj U.unop) = 𝟙 _ :=
    Equiv.symm_apply_apply SSet.yonedaEquiv (𝟙 _)
  have hw :
      (pullback.fst
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1) p ≫
        SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))) ≫
        SSet.yonedaEquiv.symm x.1 =
      pullback.snd
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1) p ≫ p := by
    rw [Category.assoc, hEq, Category.id_comp]
    have hfeq : SSet.yonedaEquiv.symm (SSet.yonedaEquiv
        ((pStarProdEquiv p Q (SSet.yonedaEquiv.symm x.1)).symm x.2).1).1 =
        SSet.yonedaEquiv.symm x.1 := congrArg SSet.yonedaEquiv.symm h1
    conv_lhs => arg 2; rw [← hfeq]
    exact pullback.condition
  have hpb_id : eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) h1.symm) ≫
      pullback.lift
        (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
        (pullback.snd _ p) hw =
      𝟙 (pullback (SSet.yonedaEquiv.symm x.1) p) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hEq, Category.comp_id, Category.id_comp]
      exact heqToHom_fst (congrArg SSet.yonedaEquiv.symm h1.symm)
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact heqToHom_snd (congrArg SSet.yonedaEquiv.symm h1.symm)
  change eqToHom (congrArg (fun b' ↦ pullback (SSet.yonedaEquiv.symm b') p) h1.symm) ≫
      pullback.lift
      (pullback.fst _ p ≫ SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)))
      (pullback.snd _ p) hw ≫ x.2 = x.2
  rw [← Category.assoc, hpb_id, Category.id_comp]

private lemma vfInternalHomVertexMap_yonedaEquiv_curry {E Q : SSet.{u}}
    (f : E ⊗ (Δ[0] : SSet.{u}) ⟶ Q) :
    internalHomVertexMap E Q (SSet.yonedaEquiv (MonoidalClosed.curry f)) =
      (ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫ f := by
  dsimp only [internalHomVertexMap]
  have hu : (SSet.unitHomEquiv ((ihom E).obj Q)).symm (SSet.yonedaEquiv (MonoidalClosed.curry f)) =
      SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫ MonoidalClosed.curry f := by
    apply (SSet.unitHomEquiv ((ihom E).obj Q)).injective
    rw [Equiv.apply_symm_apply]
    change (MonoidalClosed.curry f).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
      (MonoidalClosed.curry f).app (op ⦋0⦌) _
    congr 1; exact Subsingleton.elim _ _
  rw [hu]
  change (ρ_ E).inv ≫ MonoidalClosed.uncurry (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u}) ≫
    MonoidalClosed.curry f) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]

private lemma vfSections_vfMarkedPStarProd_hom_range {E B : SSet.{u}} (W : EdgeMarking E)
    (p : E ⟶ B) (Q : SSet.{u}) :
    SSet.Subcomplex.range
      (vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q) (vfMarkedPStarProd W p Q).ι rfl ≫
        (vfSections_pStarProd_iso p Q).hom) ≤
      relativeInternalHom (vfStrictVerticalEdgeMarking p W) Q := by
  rintro U _ ⟨s, rfl⟩ j
  intro e ⟨⟨b, hb⟩, hWe⟩
  let v0 : (vfSections (vfMarkedPStarProdProj W p Q)) _⦋0⦌ :=
    (vfSections (vfMarkedPStarProdProj W p Q)).map (SimplexCategory.const ⦋0⦌ U.unop j).op s
  let sv : B ⊗ (Δ[0] : SSet.{u}) ⟶ (vfMarkedPStarProd W p Q : SSet.{u}) :=
    (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) (op ⦋0⦌) v0).1
  let bVert : (vfMarkedPStarProd W p Q : SSet.{u}) _⦋0⦌ :=
    sv.app (op ⦋0⦌) (b, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  have hbVert_base : bVert.val.1 = b := by
    have h := congrFun (congrArg (fun t ↦ t.app (op ⦋0⦌))
      (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) (op ⦋0⦌) v0).2)
      (b, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    exact h
  have hbVert_inv : InvertsMarkedEdges
      (pullbackEdgeMarkingAlong
        (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p) W) bVert.val.2 :=
    (mem_fullSubcomplexOnVertices_zero_iff _ _ _).1 bVert.property
  let eFib : (pullback (SSet.yonedaEquiv.symm bVert.val.1) p) _⦋1⦌ :=
    SSet.yonedaEquiv (pullback.lift
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (SSet.yonedaEquiv.symm e)
      (by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb,
          hbVert_base]
        have h0 : (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
            (Δ[0] : SSet.{u}).σ (0 : Fin 1) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) :=
          Subsingleton.elim _ _
        change (SSet.yonedaEquiv.symm b).app (op ⦋1⦌)
          ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋1⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = B.σ (0 : Fin 1) b
        rw [h0]
        have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm b)
          (SimplexCategory.σ (0 : Fin 1)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
        have h0b : (SSet.yonedaEquiv.symm b).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = b :=
          Equiv.apply_symm_apply SSet.yonedaEquiv b
        rw [h0b] at hnat
        exact hnat.symm))
  have heFib_marked :
      (pullbackEdgeMarkingAlong (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p) W).marked
        eFib := by
    change W.marked ((pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p).app (op ⦋1⦌) eFib)
    have hsnd : (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p).app (op ⦋1⦌) eFib = e := by
      dsimp only [eFib]
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    rw [hsnd]
    exact hWe
  have hEdgeEq :
      (internalHomVertexMap E Q
        ((vfSectionsMap (vfMarkedPStarProd W p Q).ι rfl ≫
          (vfSections_pStarProd_iso p Q).hom).app (op ⦋0⦌) v0)).app (op ⦋1⦌) e =
      bVert.val.2.app (op ⦋1⦌) eFib := by
    let s₀ := (vfSectionsMap (vfMarkedPStarProd W p Q).ι rfl).app (op ⦋0⦌) v0
    let h₀ := vfSectionsSimplexEquiv (pStarProdProj p Q) (op ⦋0⦌) s₀
    have hh₀ : h₀.1 = sv ≫ (vfMarkedPStarProd W p Q).ι :=
      (vfSectionsSimplexEquiv_map_comp (vfMarkedPStarProd W p Q).ι rfl (op ⦋0⦌) v0).symm
    have hL : internalHomVertexMap E Q
        ((vfSectionsMap (vfMarkedPStarProd W p Q).ι rfl ≫
          (vfSections_pStarProd_iso p Q).hom).app (op ⦋0⦌) v0) =
        (ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
          (vfPullbackFstIsoTensor p).inv ≫ pStarProdEquiv p Q _ h₀ :=
      vfInternalHomVertexMap_yonedaEquiv_curry _
    rw [hL]
    let bMap : (Δ[0] : SSet.{u}) ⟶ B ⊗ (Δ[0] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm bVert.val.1) (𝟙 (Δ[0] : SSet.{u}))
    have hbMap_fst : bMap ≫ CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u}) =
        SSet.yonedaEquiv.symm bVert.val.1 := by simp [bMap]
    have hbMap_h₀ : bMap ≫ h₀.1 = SSet.yonedaEquiv.symm bVert.val := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hh₀]
      change (sv ≫ (vfMarkedPStarProd W p Q).ι).app (op ⦋0⦌) (SSet.yonedaEquiv bMap) = bVert.val
      have hyb : SSet.yonedaEquiv bMap = (b, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
        apply Prod.ext
        · change (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})).app (op ⦋0⦌)
              (SSet.yonedaEquiv bMap) = b
          rw [← SSet.yonedaEquiv_comp, hbMap_fst, Equiv.apply_symm_apply, hbVert_base]
        · exact Subsingleton.elim _ _
      rw [hyb]
      rfl
    have hnat := pStarProdEquiv_natural p Q bMap hbMap_fst h₀
    have hsub : (⟨bMap ≫ h₀.1, by rw [Category.assoc, h₀.2, hbMap_fst]⟩ :
        { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q //
          g ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm bVert.val.1 }) =
        ⟨SSet.yonedaEquiv.symm bVert.val, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl⟩ := Subtype.ext hbMap_h₀
    have hb2 : bVert.val.2 =
        pullback.lift (pullback.fst (SSet.yonedaEquiv.symm bVert.val.1) p ≫ bMap)
          (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p)
          (by rw [Category.assoc, hbMap_fst, pullback.condition]) ≫
        pStarProdEquiv p Q (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) h₀ := by
      rw [← hnat, hsub, pStarProdEquiv_yoneda]
    rw [hb2]
    have hpt :
        ((pullback.lift (pullback.fst (SSet.yonedaEquiv.symm bVert.val.1) p ≫ bMap)
          (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p)
          (by rw [Category.assoc, hbMap_fst, pullback.condition])).app (op ⦋1⦌) eFib) =
        (((ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
          (vfPullbackFstIsoTensor p).inv).app (op ⦋1⦌) e) := by
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have hsnd : (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p).app (op ⦋1⦌) eFib = e := by
            dsimp only [eFib]
            rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
          have hL1 : (pullback.fst (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) p ≫
              CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})).app (op ⦋1⦌)
              (((ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
                (vfPullbackFstIsoTensor p).inv).app (op ⦋1⦌) e) = p.app (op ⦋1⦌) e := by
            have hc : ((ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
                (vfPullbackFstIsoTensor p).inv) ≫
                pullback.fst (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) p ≫
                CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u}) = p := by
              simp [vfPullbackFstIsoTensor]
            exact congrFun (congrArg (fun u ↦ u.app (op ⦋1⦌)) hc) e
          have hR1 : (pullback.lift (pullback.fst (SSet.yonedaEquiv.symm bVert.val.1) p ≫ bMap)
              (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p)
              (by rw [Category.assoc, hbMap_fst, pullback.condition]) ≫
              pullback.fst (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) p ≫
              CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})).app (op ⦋1⦌) eFib =
              p.app (op ⦋1⦌) e := by
            rw [pullback.lift_fst_assoc, Category.assoc, hbMap_fst, pullback.condition]
            exact congrArg (p.app (op ⦋1⦌)) hsnd
          exact hR1.trans hL1.symm
        · apply SSet.yonedaEquiv.injective; exact Subsingleton.elim _ _
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        have hsnd : (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p).app (op ⦋1⦌) eFib = e := by
          dsimp only [eFib]
          rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
        have hR2 : (pullback.lift (pullback.fst (SSet.yonedaEquiv.symm bVert.val.1) p ≫ bMap)
            (pullback.snd (SSet.yonedaEquiv.symm bVert.val.1) p)
            (by rw [Category.assoc, hbMap_fst, pullback.condition]) ≫
            pullback.snd (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) p).app (op ⦋1⦌) eFib =
            e := by
          rw [pullback.lift_snd]; exact hsnd
        have hL2 : (((ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
            (vfPullbackFstIsoTensor p).inv) ≫
            pullback.snd (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) p).app (op ⦋1⦌) e =
            e := by
          have hc : ((ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
              (vfPullbackFstIsoTensor p).inv) ≫
              pullback.snd (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) p = 𝟙 E := by
            simp [vfPullbackFstIsoTensor]
          exact congrFun (congrArg (fun u ↦ u.app (op ⦋1⦌)) hc) e
        exact hR2.trans hL2.symm
    exact (congrArg ((pStarProdEquiv p Q (CartesianMonoidalCategory.fst B (Δ[0] : SSet.{u})) h₀).app
      (op ⦋1⦌)) hpt).symm
  have hInvE := hbVert_inv eFib heFib_marked
  have hnatS := NatTrans.naturality_apply
    (vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q) (vfMarkedPStarProd W p Q).ι rfl ≫
      (vfSections_pStarProd_iso p Q).hom)
    (SimplexCategory.const ⦋0⦌ U.unop j).op s
  change EdgeIsEquivalence ((SSet.Edge.mk' e).map (internalHomVertexMap E Q
    (((ihom E).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop j).op
      ((vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q) (vfMarkedPStarProd W p Q).ι rfl ≫
        (vfSections_pStarProd_iso p Q).hom).app U s))))
  rw [← hnatS]
  have hMkEq : ((SSet.Edge.mk' e).map (internalHomVertexMap E Q
      ((vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q) (vfMarkedPStarProd W p Q).ι rfl ≫
        (vfSections_pStarProd_iso p Q).hom).app (op ⦋0⦌) v0))).edge =
      ((SSet.Edge.mk' eFib).map bVert.val.2).edge := hEdgeEq
  exact vfEdgeIsEquivalence_of_edge_eq hMkEq.symm hInvE

private lemma vfSections_vfMarkedPStarProd_inv_range {E B : SSet.{u}} (W : EdgeMarking E)
    (p : E ⟶ B) (Q : SSet.{u}) (U : SimplexCategoryᵒᵖ)
    (t : (relativeInternalHom (vfStrictVerticalEdgeMarking p W) Q : SSet.{u}).obj U) :
    SSet.Subcomplex.range
      (vfSectionsSimplexEquiv (pStarProdProj p Q) U
        ((vfSections_pStarProd_iso p Q).inv.app U t.val)).1 ≤
      vfMarkedPStarProd W p Q := by
  let sAmb : (vfSections (pStarProdProj p Q)).obj U :=
    (vfSections_pStarProd_iso p Q).inv.app U t.val
  let hAmb := vfSectionsSimplexEquiv (pStarProdProj p Q) U sAmb
  rintro V _ ⟨⟨b, a⟩, rfl⟩ j
  intro e he
  let eE : E _⦋1⦌ := (pullback.snd _ p).app (op ⦋1⦌) e
  let b0 : B _⦋0⦌ :=
    ((pStarProd p Q).map (SimplexCategory.const ⦋0⦌ V.unop j).op (hAmb.1.app V (b, a))).1
  have heStrict : (vfStrictVerticalEdgeMarking p W).marked eE := by
    refine ⟨⟨b0, ?_⟩, he⟩
    have hcond := congrFun (congrArg (fun u ↦ u.app (op ⦋1⦌))
      (pullback.condition (f := SSet.yonedaEquiv.symm b0) (g := p))) e
    dsimp only [NatTrans.comp_app, TypeCat.ofHom_apply, types_comp_apply] at hcond
    rw [← hcond]
    have h0 : (pullback.fst (SSet.yonedaEquiv.symm b0) p).app (op ⦋1⦌) e =
        (Δ[0] : SSet.{u}).σ (0 : Fin 1) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) :=
      Subsingleton.elim _ _
    rw [h0]
    have hnat := NatTrans.naturality_apply (SSet.yonedaEquiv.symm b0)
      (SimplexCategory.σ (0 : Fin 1)).op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    have h0b : (SSet.yonedaEquiv.symm b0).app (op ⦋0⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = b0 :=
      Equiv.apply_symm_apply SSet.yonedaEquiv b0
    rw [h0b] at hnat
    exact hnat.symm
  let a0 : (SSet.stdSimplex.obj U.unop) _⦋0⦌ :=
    (SSet.stdSimplex.obj U.unop).map (SimplexCategory.const ⦋0⦌ V.unop j).op a
  let jU : Fin (U.unop.len + 1) := SSet.stdSimplex.obj₀Equiv a0
  have ht0 : InvertsMarkedEdges (vfStrictVerticalEdgeMarking p W)
      (internalHomVertexMap E Q
        (((ihom E).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop jU).op t.val)) :=
    t.property jU
  have hInvE := ht0 eE heStrict
  let cV : (Δ[0] : SSet.{u}) ⟶ SSet.stdSimplex.obj V.unop :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ V.unop j)
  have hEval : pStarProdEquiv p Q (CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj U.unop))
      hAmb = (vfPullbackFstIsoTensor p).hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t.val) := by
    dsimp only [hAmb, sAmb, vfSections_pStarProd_iso, TypeCat.ofHom_apply]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let ba_pt : (B ⊗ SSet.stdSimplex.obj U.unop).obj (op V.unop) := (b, a)
  let ba : (SSet.stdSimplex.obj V.unop) ⟶ B ⊗ SSet.stdSimplex.obj U.unop :=
    SSet.yonedaEquiv.symm ba_pt
  let ba0 : (Δ[0] : SSet.{u}) ⟶ B ⊗ SSet.stdSimplex.obj U.unop := cV ≫ ba
  have hba_eq : SSet.yonedaEquiv ba = ba_pt :=
    Equiv.apply_symm_apply SSet.yonedaEquiv ba_pt
  have hba_fst : ba ≫ CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj U.unop) =
      SSet.yonedaEquiv.symm b := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hba_eq]
    rfl
  have hba0_fst : ba0 ≫ CartesianMonoidalCategory.fst B (SSet.stdSimplex.obj U.unop) =
      SSet.yonedaEquiv.symm b0 := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hsec : ((hAmb.1.app V) (b, a)).fst = b :=
      congrFun (congrArg (fun u ↦ u.app V) hAmb.2) (b, a)
    have hnatp := NatTrans.naturality_apply (pStarProdProj p Q)
      (SimplexCategory.const ⦋0⦌ V.unop j).op (hAmb.1.app V (b, a))
    dsimp only [NatTrans.comp_app, TypeCat.ofHom_apply, types_comp_apply,
      pStarProdProj] at hnatp
    rw [hsec] at hnatp
    dsimp only [ba0]
    rw [Category.assoc, hba_fst]
    dsimp only [cV]
    rw [← vfYonedaEquiv_symm_map_op, Equiv.apply_symm_apply]
    exact hnatp.symm
  have hba_snd : ba ≫ CartesianMonoidalCategory.snd B (SSet.stdSimplex.obj U.unop) =
      SSet.yonedaEquiv.symm a := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hba_eq]
    rfl
  have hba0_snd : ba0 ≫ CartesianMonoidalCategory.snd B (SSet.stdSimplex.obj U.unop) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop jU) := by
    apply SSet.yonedaEquiv.injective
    dsimp only [ba0]
    rw [Category.assoc, hba_snd]
    dsimp only [cV]
    rw [← vfYonedaEquiv_symm_map_op, Equiv.apply_symm_apply]
    apply SSet.stdSimplex.obj₀Equiv.injective
    rfl
  have hnat := pStarProdEquiv_natural p Q ba0 hba0_fst hAmb
  have hcomp := congrFun (congrArg (fun u ↦ u.app (op ⦋1⦌)) hnat) e
  rw [hEval] at hcomp
  let gx0 : (pStarProd p Q).obj (op ⦋0⦌) :=
    (pStarProd p Q).map (SimplexCategory.const ⦋0⦌ V.unop j).op (hAmb.1.app V (b, a))
  have hba0_hAmb : ba0 ≫ hAmb.1 = SSet.yonedaEquiv.symm gx0 := by
    have hba_hAmb : ba ≫ hAmb.1 = SSet.yonedaEquiv.symm (hAmb.1.app V (b, a)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hba_eq]
    dsimp only [ba0]
    rw [Category.assoc, hba_hAmb]
    dsimp only [cV]
    rw [← vfYonedaEquiv_symm_map_op]
  have hlhs : (pStarProdEquiv p Q (SSet.yonedaEquiv.symm b0)
      ⟨ba0 ≫ hAmb.1, by rw [Category.assoc, hAmb.2, hba0_fst]⟩).app (op ⦋1⦌) e =
      gx0.2.app (op ⦋1⦌) e := by
    have hsub : (⟨ba0 ≫ hAmb.1, by rw [Category.assoc, hAmb.2, hba0_fst]⟩ :
        { g : (Δ[0] : SSet.{u}) ⟶ pStarProd p Q //
          g ≫ pStarProdProj p Q = SSet.yonedaEquiv.symm gx0.1 }) =
        ⟨SSet.yonedaEquiv.symm gx0, by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rfl⟩ := Subtype.ext hba0_hAmb
    exact congrFun (congrArg (fun u ↦ u.app (op ⦋1⦌))
      ((congrArg (pStarProdEquiv p Q (SSet.yonedaEquiv.symm gx0.1)) hsub).trans
        (pStarProdEquiv_yoneda p Q gx0))) e
  rw [hlhs] at hcomp
  have hrhs :
      (pullback.lift (pullback.fst (SSet.yonedaEquiv.symm b0) p ≫ ba0)
        (pullback.snd (SSet.yonedaEquiv.symm b0) p)
        (by rw [Category.assoc, hba0_fst, pullback.condition]) ≫
        (vfPullbackFstIsoTensor p).hom ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t.val)).app (op ⦋1⦌) e =
      (internalHomVertexMap E Q
        (((ihom E).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop jU).op t.val)).app (op ⦋1⦌) eE := by
    have hfac :
        pullback.lift (pullback.fst (SSet.yonedaEquiv.symm b0) p ≫ ba0)
          (pullback.snd (SSet.yonedaEquiv.symm b0) p)
          (by rw [Category.assoc, hba0_fst, pullback.condition]) ≫
          (vfPullbackFstIsoTensor p).hom =
        pullback.snd (SSet.yonedaEquiv.symm b0) p ≫ (ρ_ E).inv ≫
          (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
          (E ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop jU)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [vfPullbackFstIsoTensor]
      · simp [vfPullbackFstIsoTensor, hba0_snd]
        rw [← Category.assoc]
        congr 1
        apply SSet.stdSimplex.isTerminalObj₀.hom_ext
    have hvt :
        internalHomVertexMap E Q
          (((ihom E).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop jU).op t.val) =
        (ρ_ E).inv ≫ (E ◁ SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
          (E ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop jU)) ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t.val) := by
      have h1 : (((ihom E).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop jU).op t.val) =
          SSet.yonedaEquiv (MonoidalClosed.curry
            ((E ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ U.unop jU)) ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t.val))) := by
        rw [← MonoidalClosed.uncurry_natural_left, MonoidalClosed.curry_uncurry,
          ← vfYonedaEquiv_symm_map_op, Equiv.apply_symm_apply]
      rw [h1, vfInternalHomVertexMap_yonedaEquiv_curry]
    have hmap :
        pullback.lift (pullback.fst (SSet.yonedaEquiv.symm b0) p ≫ ba0)
          (pullback.snd (SSet.yonedaEquiv.symm b0) p)
          (by rw [Category.assoc, hba0_fst, pullback.condition]) ≫
          (vfPullbackFstIsoTensor p).hom ≫
          MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t.val) =
        pullback.snd (SSet.yonedaEquiv.symm b0) p ≫
          internalHomVertexMap E Q
            (((ihom E).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop jU).op t.val) := by
      rw [← Category.assoc, hfac, Category.assoc, Category.assoc, Category.assoc, hvt]
    exact congrFun (congrArg (fun u ↦ u.app (op ⦋1⦌)) hmap) e
  have hEdgeEq :
      ((SSet.Edge.mk' e).map gx0.2).edge =
      ((SSet.Edge.mk' eE).map
        (internalHomVertexMap E Q
          (((ihom E).obj Q).map (SimplexCategory.const ⦋0⦌ U.unop jU).op t.val))).edge :=
    hcomp.trans hrhs
  exact vfEdgeIsEquivalence_of_edge_eq hEdgeEq.symm hInvE

/-- Strict isomorphism
`vfSections (vfMarkedPStarProdProj W p Q) ≅ relativeInternalHom (vfStrictVerticalEdgeMarking p W) Q`. -/
def vfSections_vfMarkedPStarProd_iso {E B : SSet.{u}} (W : EdgeMarking E) (p : E ⟶ B)
    (Q : SSet.{u}) :
    vfSections (vfMarkedPStarProdProj W p Q) ≅
      (relativeInternalHom (vfStrictVerticalEdgeMarking p W) Q : SSet.{u}) where
  hom := SSet.Subcomplex.lift
    (vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q) (vfMarkedPStarProd W p Q).ι rfl ≫
      (vfSections_pStarProd_iso p Q).hom)
    (vfSections_vfMarkedPStarProd_hom_range W p Q)
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun t ↦
        (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) U).symm
          ⟨SSet.Subcomplex.lift
            (vfSectionsSimplexEquiv (pStarProdProj p Q) U
              ((vfSections_pStarProd_iso p Q).inv.app U t.val)).1
            (vfSections_vfMarkedPStarProd_inv_range W p Q U t), by
            rw [vfMarkedPStarProdProj, ← Category.assoc, SSet.Subcomplex.lift_ι]
            exact (vfSectionsSimplexEquiv (pStarProdProj p Q) U
              ((vfSections_pStarProd_iso p Q).inv.app U t.val)).2⟩
      naturality := fun U V α ↦ by
        apply ConcreteCategory.hom_ext; intro t
        dsimp only [TypeCat.ofHom_apply, types_comp_apply]
        apply (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) V).injective
        apply Subtype.ext
        apply (cancel_mono (vfMarkedPStarProd W p Q).ι).1
        rw [Equiv.apply_symm_apply]
        dsimp only
        rw [SSet.Subcomplex.lift_ι]
        have hnat := NatTrans.naturality_apply (vfSections_pStarProd_iso p Q).inv α t.val
        symm
        change (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) V
            ((vfSections (vfMarkedPStarProdProj W p Q)).map α _)).1 ≫
            (vfMarkedPStarProd W p Q).ι = _
        rw [vfSectionsSimplexEquiv_map_comp (q₁ := vfMarkedPStarProdProj W p Q)
            (vfMarkedPStarProd W p Q).ι rfl V,
          NatTrans.naturality_apply (vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q)
            (vfMarkedPStarProd W p Q).ι rfl) α]
        have hstep : (vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q)
            (vfMarkedPStarProd W p Q).ι rfl).app U
            ((vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) U).symm
              ⟨SSet.Subcomplex.lift
                (vfSectionsSimplexEquiv (pStarProdProj p Q) U
                  ((vfSections_pStarProd_iso p Q).inv.app U t.val)).1
                (vfSections_vfMarkedPStarProd_inv_range W p Q U t), by
                rw [vfMarkedPStarProdProj, ← Category.assoc, SSet.Subcomplex.lift_ι]
                exact (vfSectionsSimplexEquiv (pStarProdProj p Q) U
                  ((vfSections_pStarProd_iso p Q).inv.app U t.val)).2⟩) =
            (vfSections_pStarProd_iso p Q).inv.app U t.val := by
          apply (vfSectionsSimplexEquiv (pStarProdProj p Q) U).injective
          apply Subtype.ext
          rw [← vfSectionsSimplexEquiv_map_comp (q₁ := vfMarkedPStarProdProj W p Q)
              (vfMarkedPStarProd W p Q).ι rfl U,
            Equiv.apply_symm_apply]
          exact SSet.Subcomplex.lift_ι _ (vfSections_vfMarkedPStarProd_inv_range W p Q U t)
        rw [hstep, ← hnat]
        rfl }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro s
    dsimp only [NatTrans.comp_app, NatTrans.id_app, TypeCat.ofHom_apply, types_comp_apply,
      types_id_apply]
    apply (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) U).injective
    apply Subtype.ext
    apply (cancel_mono (vfMarkedPStarProd W p Q).ι).1
    rw [Equiv.apply_symm_apply]
    dsimp only
    rw [SSet.Subcomplex.lift_ι]
    have hhi := congrFun (congrArg (fun u ↦ u.app U) (vfSections_pStarProd_iso p Q).hom_inv_id)
      ((vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q) (vfMarkedPStarProd W p Q).ι rfl).app U s)
    dsimp only [NatTrans.comp_app, NatTrans.id_app, TypeCat.ofHom_apply, types_comp_apply,
      types_id_apply] at hhi
    change (vfSectionsSimplexEquiv (pStarProdProj p Q) U
        ((vfSections_pStarProd_iso p Q).inv.app U
          ((vfSections_pStarProd_iso p Q).hom.app U
            ((vfSectionsMap (q₁ := vfMarkedPStarProdProj W p Q)
              (vfMarkedPStarProd W p Q).ι rfl).app U s)))).1 = _
    rw [hhi]
    exact (vfSectionsSimplexEquiv_map_comp (q₁ := vfMarkedPStarProdProj W p Q)
      (vfMarkedPStarProd W p Q).ι rfl U s).symm
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t
    apply Subtype.ext
    dsimp only [NatTrans.comp_app, NatTrans.id_app, TypeCat.ofHom_apply, types_comp_apply,
      types_id_apply]
    let sM := (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) U).symm
      ⟨SSet.Subcomplex.lift
        (vfSectionsSimplexEquiv (pStarProdProj p Q) U
          ((vfSections_pStarProd_iso p Q).inv.app U t.val)).1
        (vfSections_vfMarkedPStarProd_inv_range W p Q U t), by
        rw [vfMarkedPStarProdProj, ← Category.assoc, SSet.Subcomplex.lift_ι]
        exact (vfSectionsSimplexEquiv (pStarProdProj p Q) U
          ((vfSections_pStarProd_iso p Q).inv.app U t.val)).2⟩
    have hstep : (vfSectionsMap (vfMarkedPStarProd W p Q).ι rfl).app U sM =
        (vfSections_pStarProd_iso p Q).inv.app U t.val := by
      apply (vfSectionsSimplexEquiv (pStarProdProj p Q) U).injective
      apply Subtype.ext
      rw [← vfSectionsSimplexEquiv_map_comp (vfMarkedPStarProd W p Q).ι rfl U sM]
      change (vfSectionsSimplexEquiv (vfMarkedPStarProdProj W p Q) U sM).1 ≫
        (vfMarkedPStarProd W p Q).ι = _
      dsimp only [sM]
      rw [Equiv.apply_symm_apply]
      exact SSet.Subcomplex.lift_ι _ (vfSections_vfMarkedPStarProd_inv_range W p Q U t)
    have hcomp := congrFun (congrArg (fun u ↦ u.app U) (vfSections_pStarProd_iso p Q).inv_hom_id)
      t.val
    dsimp only [NatTrans.comp_app, NatTrans.id_app, TypeCat.ofHom_apply, types_comp_apply,
      types_id_apply] at hcomp
    change (vfSections_pStarProd_iso p Q).hom.app U
      ((vfSectionsMap (vfMarkedPStarProd W p Q).ι rfl).app U sM) = t.val
    rw [hstep, hcomp]

/-- Fiberwise-to-sections localization theorem: if `φ : E₁ ⟶ E₂` over `B` induces a bicategorical
equivalence `pStarProd p₂ Q.obj ⟶ vfMarkedPStarProd W p₁ Q.obj` over `B` (with `(ihom B).map` of
both projections being `QCatIsofibration`s), then `φ` satisfies
`MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ`. -/
theorem vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence
    {E₁ E₂ : SSet.QCat.{u}} {B : SSet.{u}} [SSet.Quasicategory B]
    {p₁ : E₁.obj ⟶ B} {p₂ : E₂.obj ⟶ B}
    (φ : E₁ ⟶ E₂) (hφ : φ.hom ≫ p₂ = p₁) (W : EdgeMarking E₁.obj)
    (hInv : InvertsMarkedEdges (vfStrictVerticalEdgeMarking p₁ W) φ.hom)
    (hInner : ∀ Q : SSet.QCat.{u},
      SSet.InnerFibration (pStarProdProj p₂ Q.obj) ∧
      SSet.InnerFibration (vfMarkedPStarProdProj W p₁ Q.obj))
    (hLift : ∀ Q : SSet.QCat.{u},
      ∃ (ψ : pStarProd p₂ Q.obj ⟶ (vfMarkedPStarProd W p₁ Q.obj : SSet.{u})),
        ψ ≫ (vfMarkedPStarProd W p₁ Q.obj).ι = vfPStarProdPrecomp φ.hom hφ Q.obj ∧
        QCatIsofibration ((ihom B).map (pStarProdProj p₂ Q.obj)) ∧
        QCatIsofibration ((ihom B).map (vfMarkedPStarProdProj W p₁ Q.obj)) ∧
        (have : SSet.Quasicategory Q.obj := Q.property
         have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := (hInner Q).1
         have : SSet.InnerFibration (vfMarkedPStarProdProj W p₁ Q.obj) := (hInner Q).2
         have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
           SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
         have : SSet.Quasicategory (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}) :=
           SSet.quasicategory_of_innerFibration (vfMarkedPStarProdProj W p₁ Q.obj)
         IsBicategoricalEquivalence
           (ObjectProperty.homMk ψ :
             (⟨pStarProd p₂ Q.obj, inferInstance⟩ : SSet.QCat.{u}) ⟶
               ⟨vfMarkedPStarProd W p₁ Q.obj, inferInstance⟩))) :
    MappingQuasicategoryLocalizationProperty (vfStrictVerticalEdgeMarking p₁ W) φ := by
  refine ⟨hInv, fun Q ↦ ?_⟩
  have : SSet.Quasicategory Q.obj := Q.property
  obtain ⟨hInner₂, hInner₁⟩ := hInner Q
  have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) := hInner₂
  have : SSet.InnerFibration (vfMarkedPStarProdProj W p₁ Q.obj) := hInner₁
  have : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
    SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
  have : SSet.Quasicategory (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}) :=
    SSet.quasicategory_of_innerFibration (vfMarkedPStarProdProj W p₁ Q.obj)
  obtain ⟨ψ, hψι, hIso₂, hIso₁, hψEq⟩ := hLift Q
  have hψp : ψ ≫ vfMarkedPStarProdProj W p₁ Q.obj = pStarProdProj p₂ Q.obj := by
    rw [vfMarkedPStarProdProj, ← Category.assoc, hψι, vfPStarProdPrecomp_proj]
  have hMapEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk ((ihom B).map ψ) :
        internalHomQCat B (pStarProd p₂ Q.obj) inferInstance ⟶
          internalHomQCat B (vfMarkedPStarProd W p₁ Q.obj : SSet.{u}) inferInstance) :=
    internalHomPostcomp_isBicategoricalEquivalence hψEq B
  have hPB2 := IsPullback.of_hasPullback
    (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
    ((ihom B).map (pStarProdProj p₂ Q.obj))
  have hPB1 := IsPullback.of_hasPullback
    (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
    ((ihom B).map (vfMarkedPStarProdProj W p₁ Q.obj))
  have : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
      ((ihom B).map (pStarProdProj p₂ Q.obj))) :=
    (qcatIsofibration_of_isPullback hPB2 hIso₂).innerFibration
  have : SSet.InnerFibration (pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
      ((ihom B).map (vfMarkedPStarProdProj W p₁ Q.obj))) :=
    (qcatIsofibration_of_isPullback hPB1 hIso₁).innerFibration
  have : SSet.Quasicategory (vfSections (pStarProdProj p₂ Q.obj)) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
        ((ihom B).map (pStarProdProj p₂ Q.obj)))
  have : SSet.Quasicategory (vfSections (vfMarkedPStarProdProj W p₁ Q.obj)) :=
    SSet.quasicategory_of_innerFibration
      (pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
        ((ihom B).map (vfMarkedPStarProdProj W p₁ Q.obj)))
  have hSecEq : IsBicategoricalEquivalence
      (ObjectProperty.homMk (vfSectionsMap ψ hψp) :
        (⟨vfSections (pStarProdProj p₂ Q.obj), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨vfSections (vfMarkedPStarProdProj W p₁ Q.obj), inferInstance⟩) := by
    have : SSet.Quasicategory ((ihom B).obj (pStarProd p₂ Q.obj)) := quasicategory_ihom
    have : SSet.Quasicategory ((ihom B).obj (vfMarkedPStarProd W p₁ Q.obj : SSet.{u})) :=
      quasicategory_ihom
    have : SSet.Quasicategory ((ihom B).obj B) := quasicategory_ihom
    have h1 := isBicategoricalEquivalence_pullback_right_of_isofibration
      hPB2 hPB1 hIso₂ hIso₁ ((ihom B).map ψ) (by rw [← Functor.map_comp, hψp]) hMapEq
    have heqLift : hPB1.lift
        (pullback.fst (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
          ((ihom B).map (pStarProdProj p₂ Q.obj)))
        (pullback.snd (endpointVertex ((ihom B).obj B) (vfSectionsIdVertex B))
          ((ihom B).map (pStarProdProj p₂ Q.obj)) ≫ (ihom B).map ψ)
        (by rw [Category.assoc, ← Functor.map_comp, hψp, pullback.condition]) =
        vfSectionsMap ψ hψp := by
      apply pullback.hom_ext <;> simp [vfSectionsMap]
    exact Eq.mp (congrArg IsBicategoricalEquivalence
      (ObjectProperty.hom_ext SSet.Quasicategory heqLift)) h1
  let e₂ := vfSections_pStarProd_iso p₂ Q.obj
  let e₁ := vfSections_vfMarkedPStarProd_iso W p₁ Q.obj
  have hsq : e₂.inv ≫ vfSectionsMap ψ hψp ≫ e₁.hom =
      internalHomPrecompToRelative (vfStrictVerticalEdgeMarking p₁ W) φ.hom Q.obj hInv := by
    apply (cancel_mono (relativeInternalHom (vfStrictVerticalEdgeMarking p₁ W) Q.obj).ι).1
    rw [internalHomPrecompToRelative_comp_inclusion]
    rw [Category.assoc, Category.assoc]
    have he1 : e₁.hom ≫ (relativeInternalHom (vfStrictVerticalEdgeMarking p₁ W) Q.obj).ι =
        vfSectionsMap (q₁ := vfMarkedPStarProdProj W p₁ Q.obj) (vfMarkedPStarProd W p₁ Q.obj).ι rfl ≫
          (vfSections_pStarProd_iso p₁ Q.obj).hom :=
      by
        dsimp only [e₁, vfSections_vfMarkedPStarProd_iso]
        exact SSet.Subcomplex.lift_ι _ (vfSections_vfMarkedPStarProd_hom_range W p₁ Q.obj)
    rw [he1]
    have hcomp : vfSectionsMap ψ hψp ≫
        vfSectionsMap (q₁ := vfMarkedPStarProdProj W p₁ Q.obj) (vfMarkedPStarProd W p₁ Q.obj).ι rfl =
        vfSectionsMap (vfPStarProdPrecomp φ.hom hφ Q.obj) (vfPStarProdPrecomp_proj φ.hom hφ Q.obj) := by
      apply pullback.hom_ext
      · simp [vfSectionsMap]
      · simp only [vfSectionsMap, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        rw [← Functor.map_comp, hψι]
    change e₂.inv ≫
        (vfSectionsMap ψ hψp ≫
          vfSectionsMap (q₁ := vfMarkedPStarProdProj W p₁ Q.obj) (vfMarkedPStarProd W p₁ Q.obj).ι rfl) ≫
        (vfSections_pStarProd_iso p₁ Q.obj).hom = _
    rw [hcomp, vfSectionsMap_vfPStarProdPrecomp_comm φ.hom hφ Q.obj, ← Category.assoc,
      e₂.inv_hom_id, Category.id_comp]
  have : SSet.Quasicategory (relativeInternalHom (vfStrictVerticalEdgeMarking p₁ W) Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory _
  let iso₂Q : internalHomQCat E₂.obj Q.obj inferInstance ≅
      (⟨vfSections (pStarProdProj p₂ Q.obj), inferInstance⟩ : SSet.QCat.{u}) :=
    ObjectProperty.isoMk SSet.Quasicategory e₂.symm
  let iso₁Q : (⟨vfSections (vfMarkedPStarProdProj W p₁ Q.obj), inferInstance⟩ : SSet.QCat.{u}) ≅
      relativeInternalHomQCat (vfStrictVerticalEdgeMarking p₁ W) Q.obj inferInstance :=
    ObjectProperty.isoMk SSet.Quasicategory e₁
  have hTot : IsBicategoricalEquivalence
      (iso₂Q.hom ≫
        (ObjectProperty.homMk (vfSectionsMap ψ hψp) :
          (⟨vfSections (pStarProdProj p₂ Q.obj), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨vfSections (vfMarkedPStarProdProj W p₁ Q.obj), inferInstance⟩) ≫
        iso₁Q.hom) :=
    (isBicategoricalEquivalence_of_strictIso iso₂Q).comp
      (hSecEq.comp (isBicategoricalEquivalence_of_strictIso iso₁Q))
  have heqHom : iso₂Q.hom ≫
      (ObjectProperty.homMk (vfSectionsMap ψ hψp) :
        (⟨vfSections (pStarProdProj p₂ Q.obj), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨vfSections (vfMarkedPStarProdProj W p₁ Q.obj), inferInstance⟩) ≫
      iso₁Q.hom =
      (ObjectProperty.homMk
        (internalHomPrecompToRelative (vfStrictVerticalEdgeMarking p₁ W) φ.hom Q.obj hInv) :
        internalHomQCat E₂.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat (vfStrictVerticalEdgeMarking p₁ W) Q.obj inferInstance) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hsq
  have hCanEq := Eq.mp (congrArg IsBicategoricalEquivalence heqHom) hTot
  have : SSet.Quasicategory ((ihom E₁.obj).obj Q.obj) := quasicategory_ihom
  exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical
    (vfStrictVerticalEdgeMarking p₁ W) φ Q hInv quasicategory_ihom hCanEq⟩

end PStarProdFiberAndSectionsBridge

/-! ## Section 3: Direct-DG Under-Slice Closure & Arrow Localization Wiring -/

section DirectDGUnderSliceClosure

open MetrizableBoundedComplexes

/-- The canonical comparison map from `edgeSourceFiber A K` to the pullback of
`edgeSourceFiberTarget L (ell K)` along `ell : A ⟶ L`, over `A`. -/
def vfEdgeSourceFiberToTargetPullback
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K ⟶
      pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
  pullback.lift
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K)
    (by
      have hEval : (ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom ≫
          internalHomEdgeEval₁ directDGEquivalenceForcingQCat.obj =
          internalHomEdgeEval₁ directDGHomotopyCoherentNerveQCat.obj ≫
            directDGCoherentNerveToLocalizedQCatMap.hom := by
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro f
        change (MonoidalClosed.uncurry
            ((ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom)).app V
            (((SSet.unitHomEquiv (Δ[1] : SSet.{1})).symm stdSimplex1Vertex1).app V PUnit.unit, f) =
          directDGCoherentNerveToLocalizedQCatMap.hom.app V
            ((MonoidalClosed.uncurry (𝟙 ((ihom (Δ[1] : SSet.{1})).obj
              directDGHomotopyCoherentNerveQCat.obj))).app V
              (((SSet.unitHomEquiv (Δ[1] : SSet.{1})).symm stdSimplex1Vertex1).app V PUnit.unit, f))
        rw [← Category.id_comp ((ihom (Δ[1] : SSet.{1})).map directDGCoherentNerveToLocalizedQCatMap.hom),
          MonoidalClosed.uncurry_natural_right]
        rfl
      dsimp only [edgeSourceFiberTarget, edgeSourceFiberMap, edgeSourceFiberToHom]
      rw [Category.assoc, pullback.lift_snd_assoc, Category.assoc, hEval])

@[simp]
lemma vfEdgeSourceFiberToTargetPullback_comp_fst
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    vfEdgeSourceFiberToTargetPullback K ≫
      pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) =
    edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K :=
  pullback.lift_fst _ _ _

@[simp]
lemma vfEdgeSourceFiberToTargetPullback_comp_snd
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    vfEdgeSourceFiberToTargetPullback K ≫
      pullback.snd directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) =
    edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K :=
  pullback.lift_snd _ _ _

/-- **Unconditional `QCatIsofibration`** for `pStarProdProj` of the direct-DG under-slice left
fibration `edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K`. -/
theorem directDG_edgeSourceFiberTarget_pStarProdProj_qcatIsofibration
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) (Q : SSet.QCat.{1}) :
    QCatIsofibration
      (pStarProdProj (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) Q.obj) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
    directDGHomotopyCoherentNerveQCat.property
  exact pStarProdProj_qcatIsofibration_of_leftFibration
    (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) Q

/-- **Unconditional `QCatIsofibration`** for `pStarProdProj` of the pulled-back localized under-slice
left fibration `pullback.fst ell (edgeSourceFiberTarget L (ell K))`. -/
theorem directDG_edgeSourceFiberTargetPullback_pStarProdProj_qcatIsofibration
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) (Q : SSet.QCat.{1}) :
    QCatIsofibration
      (pStarProdProj
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) Q.obj) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
    directDGHomotopyCoherentNerveQCat.property
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : LeftFibration
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
  exact pStarProdProj_qcatIsofibration_of_leftFibration _ Q

/-- **Exact equivalence between direct-DG under-slice localization and `W`-localization equivalence
of `vfEdgeSourceFiberToTargetPullback K`**:
since `pullback.snd ell (edgeSourceFiberTarget L (ell K))` is already an unconditional localization
(by `directDG_edgeSourceFiberTarget_pullback_mappingLocalization`), `edgeSourceFiberMap ell K`
satisfies `MappingQuasicategoryLocalizationProperty` at the pulled-back marking iff
`vfEdgeSourceFiberToTargetPullback K` is an `IsWLocalizationEquivalence`. -/
private lemma vfMappingLocalization_iff_isWLocalizationEquivalence_of_comp
    {X Y Z : SSet.QCat.{u}} {W₁ : EdgeMarking X.obj} {W₂ : EdgeMarking Y.obj}
    (f : X.obj ⟶ Y.obj) (hMark : ∀ e, W₁.marked e → W₂.marked (f.app (op ⦋1⦌) e))
    (g : Y ⟶ Z) (hg : MappingQuasicategoryLocalizationProperty W₂ g) :
    MappingQuasicategoryLocalizationProperty W₁
      (ObjectProperty.homMk (f ≫ g.hom) : X ⟶ Z) ↔
    IsWLocalizationEquivalence W₁ W₂ f hMark := by
  have : SSet.Quasicategory X.obj := X.property
  have : SSet.Quasicategory Y.obj := Y.property
  have : SSet.Quasicategory Z.obj := Z.property
  have hInv : InvertsMarkedEdges W₁ (f ≫ g.hom) := by
    intro e he
    have h1 := hg.1 (f.app (op ⦋1⦌) e) (hMark e he)
    have hEq : ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g.hom).edge =
        ((SSet.Edge.mk' e).map (f ≫ g.hom)).edge := rfl
    exact vfEdgeIsEquivalence_of_edge_eq hEq h1
  have hfacQ : ∀ Q : SSet.QCat.{u},
      have : SSet.Quasicategory Q.obj := Q.property
      have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
      have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
        relativeInternalHom_quasicategory_of_quasicategory W₁
      have : SSet.Quasicategory (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
        relativeInternalHom_quasicategory_of_quasicategory W₂
      (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₁ Q.obj inferInstance) =
      (ObjectProperty.homMk (internalHomPrecompToRelative W₂ g.hom Q.obj hg.1) :
        internalHomQCat Z.obj Q.obj inferInstance ⟶
          relativeInternalHomQCat W₂ Q.obj inferInstance) ≫
      relativeInternalHomPrecompQCatOfMarking f hMark Q := by
    intro Q
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₁
    have : SSet.Quasicategory (relativeInternalHom W₂ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₂
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom W₁ Q.obj).ι).1
    have hpre : ((relativeInternalHomPrecompQCatOfMarking f hMark Q).hom :
        (relativeInternalHom W₂ Q.obj : SSet.{u}) ⟶ (relativeInternalHom W₁ Q.obj : SSet.{u})) ≫
        (relativeInternalHom W₁ Q.obj).ι =
        (relativeInternalHom W₂ Q.obj).ι ≫ internalHomPrecomp f Q.obj :=
      by
        dsimp only [relativeInternalHomPrecompQCatOfMarking, ObjectProperty.homMk]
        exact SSet.Subcomplex.lift_ι _ _
    exact (internalHomPrecompToRelative_comp_inclusion W₁ (f ≫ g.hom) Q.obj hInv).trans <| by
      rw [← internalHomPrecomp_comp, ← internalHomPrecompToRelative_comp_inclusion W₂ g.hom Q.obj hg.1,
        Category.assoc, ← hpre]
      exact (Category.assoc
        (internalHomPrecompToRelative W₂ g.hom Q.obj hg.1)
        ((relativeInternalHomPrecompQCatOfMarking f hMark Q).hom :
          (relativeInternalHom W₂ Q.obj : SSet.{u}) ⟶ (relativeInternalHom W₁ Q.obj : SSet.{u}))
        (relativeInternalHom W₁ Q.obj).ι).symm
  constructor
  · intro hLoc Q
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₁
    have h1 := mappingLocalization_canonical_isBicategoricalEquivalence hLoc Q
    have h2 := mappingLocalization_canonical_isBicategoricalEquivalence hg Q
    have h1' : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
          internalHomQCat Z.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W₁ Q.obj inferInstance) := h1
    rw [hfacQ Q] at h1'
    exact IsBicategoricalEquivalence.of_comp_left h2 h1'
  · intro hW
    refine ⟨hInv, fun Q ↦ ?_⟩
    have : SSet.Quasicategory Q.obj := Q.property
    have : SSet.Quasicategory ((ihom X.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory ((ihom Z.obj).obj Q.obj) := quasicategory_ihom
    have : SSet.Quasicategory (relativeInternalHom W₁ Q.obj : SSet.{u}) :=
      relativeInternalHom_quasicategory_of_quasicategory W₁
    have h2 := mappingLocalization_canonical_isBicategoricalEquivalence hg Q
    have hcomp : IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative W₁ (f ≫ g.hom) Q.obj hInv) :
          internalHomQCat Z.obj Q.obj inferInstance ⟶
            relativeInternalHomQCat W₁ Q.obj inferInstance) := by
      rw [hfacQ Q]
      exact h2.comp (hW Q)
    exact ⟨MappingQuasicategoryLocalizationAt.ofCanonical W₁ _ Q hInv quasicategory_ihom hcomp⟩

theorem directDG_edgeSourceFiberMap_mappingLocalization_iff_targetPullback_isWLocalizationEquivalence
    (K : directDGHomotopyCoherentNerveQCat.obj _⦋0⦌) :
    have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
      directDGHomotopyCoherentNerveQCat.property
    have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
      directDGEquivalenceForcingQCat.property
    have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
    have : SSet.Quasicategory
        (edgeSourceFiber directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
      quasicategory_of_leftFibration
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (ObjectProperty.homMk
        (edgeSourceFiberMap directDGCoherentNerveToLocalizedQCatMap.hom K) :
        (⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K, inferInstance⟩ : SSet.QCat.{1}) ⟶
          ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K), inferInstance⟩) ↔
    IsWLocalizationEquivalence
      (pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (pullbackEdgeMarkingAlong
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
        directDGQCatEdgeMarking)
      (vfEdgeSourceFiberToTargetPullback K)
      (fun e he ↦ by
        change directDGQCatEdgeMarking.marked
          ((vfEdgeSourceFiberToTargetPullback K ≫
            pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
              (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
                (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))).app (op ⦋1⦌) e)
        rw [vfEdgeSourceFiberToTargetPullback_comp_fst]
        exact he) := by
  have : SSet.Quasicategory directDGHomotopyCoherentNerveQCat.obj :=
    directDGHomotopyCoherentNerveQCat.property
  have : SSet.Quasicategory directDGEquivalenceForcingQCat.obj :=
    directDGEquivalenceForcingQCat.property
  have : SSet.Quasicategory (edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K)
  have : SSet.Quasicategory
      (edgeSourceFiber directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)) :=
    quasicategory_of_leftFibration
      (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))
  have : LeftFibration
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
    leftFibration_of_isPullback
      (IsPullback.of_hasPullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
  have : SSet.Quasicategory
      (pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K))) :=
    quasicategory_of_leftFibration
      (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
  simpa [vfEdgeSourceFiberToTargetPullback_comp_snd K] using
    (vfMappingLocalization_iff_isWLocalizationEquivalence_of_comp
      (X := ⟨edgeSourceFiber directDGHomotopyCoherentNerveQCat.obj K, inferInstance⟩)
      (Y := ⟨pullback directDGCoherentNerveToLocalizedQCatMap.hom
        (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
          (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)), inferInstance⟩)
      (Z := ⟨edgeSourceFiber directDGEquivalenceForcingQCat.obj
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K), inferInstance⟩)
      (W₁ := pullbackEdgeMarkingAlong
        (edgeSourceFiberTarget directDGHomotopyCoherentNerveQCat.obj K) directDGQCatEdgeMarking)
      (W₂ := pullbackEdgeMarkingAlong
        (pullback.fst directDGCoherentNerveToLocalizedQCatMap.hom
          (edgeSourceFiberTarget directDGEquivalenceForcingQCat.obj
            (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))
        directDGQCatEdgeMarking)
      (vfEdgeSourceFiberToTargetPullback K)
      (fun e he ↦ by
        change directDGQCatEdgeMarking.marked
          ((vfEdgeSourceFiberToTargetPullback K ≫ pullback.fst _ _).app (op ⦋1⦌) e)
        rw [vfEdgeSourceFiberToTargetPullback_comp_fst]
        exact he)
      (ObjectProperty.homMk (pullback.snd _ _))
      (directDG_edgeSourceFiberTarget_pullback_mappingLocalization
        (directDGCoherentNerveToLocalizedQCatMap.hom.app (op ⦋0⦌) K)))

/-- **End-to-end direct-DG arrow localization via `pStarProdMarked` over `Fun(Δ[0], A)` +
simplex inner-horn pullback stability**:
wires `vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence` (Section 2) into
`directDG_mappingLocalization_arrow_of_sourceVerticalLocalization_and_simplex_horn`
(from `MetrizableDGRightRoofBaseChange.lean`). -/
theorem directDG_mappingLocalization_arrow_of_pStarProdMarked_and_simplex_horn
    (hVert : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hhorn : ∀ (Q : SSet.QCat.{1}) (n : ℕ) (k : Fin (n + 1))
      (_ : 0 < k) (_ : k < Fin.last n)
      (g : (Δ[n] : SSet.{1}) ⟶
        (ihom (Δ[0] : SSet.{1})).obj directDGEquivalenceForcingQCat.obj),
      have : SSet.Quasicategory Q.obj := Q.property
      IsBicategoricalEquivalence
        (ObjectProperty.homMk
          (internalHomPrecomp
            (pullback.snd (SSet.horn n k).ι
              (pullback.fst g
                (internalHomPrecomp
                  (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                  directDGEquivalenceForcingQCat.obj))) Q.obj) :
          internalHomQCat
              (pullback g (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                directDGEquivalenceForcingQCat.obj))
              Q.obj inferInstance ⟶
            internalHomQCat
              (pullback (SSet.horn n k).ι
                (pullback.fst g
                  (internalHomPrecomp
                    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
                    directDGEquivalenceForcingQCat.obj)))
              Q.obj inferInstance)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_arrow_of_sourceVerticalLocalization_and_simplex_horn hVert hhorn

end DirectDGUnderSliceClosure

end LeanLCAExactChallenge.Infinity.VerticalFiberClosure
