import LeanLCAExactChallenge.Infinity.MetrizableDGDirectStabilityBridge
import LeanLCAExactChallenge.Infinity.MetrizableDGVerticalFiberClosure
import LeanLCAExactChallenge.Infinity.QCatFiberwisePStarProdEquiv
import LeanLCAExactChallenge.Infinity.QCatArrowFibrationPullback

/-!
# Iterated Arrow Localization (`hIterFirst`) for the Direct-DG Derived ∞-Category

This module develops the structural, marking-compatibility, marking-reflection, and
fiberwise-to-total transfer machinery for the iterated arrow base-change first map
`arrowVertexBaseChangeFirstMap (δ 1) (functorQCatPostcomp Δ[1] directDGCoherentNerveToLocalizedQCatMap)`
(the `hIterFirst` hypothesis required by
`MetrizableDGDirectStabilityBridge.directDGEquivalenceForcing_stableSquareCalculus_of_components`
and `directDG_mappingLocalization_squareShape_of_arrow_and_iteratedSourceFirstMap`).
-/

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped Bicategory Simplicial
open LeanLCAExactChallenge.Infinity.FiberwisePStarProd
open LeanLCAExactChallenge.Infinity.VerticalFiberClosure
open LeanLCAExactChallenge.Infinity.DirectStabilityBridge
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes

universe u

/-! ## Section 1: Marking Compatibility & Conjugation for `ArrowVertexBaseChangePostcompIso` -/

section PostcompIsoMarking

/-- Currying swap map `(ihom K₁).obj ((ihom K₂).obj X) ⟶ (ihom K₂).obj ((ihom K₁).obj X)`. -/
private def iterIhomSwapHom (K₁ K₂ X : SSet.{u}) :
    ((ihom K₁).obj ((ihom K₂).obj X)) ⟶ ((ihom K₂).obj ((ihom K₁).obj X)) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ K₁ K₂ ((ihom K₁).obj ((ihom K₂).obj X))).inv ≫
      (β_ K₁ K₂).hom ▷ ((ihom K₁).obj ((ihom K₂).obj X)) ≫
      (α_ K₂ K₁ ((ihom K₁).obj ((ihom K₂).obj X))).hom ≫
      K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫
      (ihom.ev K₂).app X))

private lemma iterIhomSwapHom_comp_swap (K₁ K₂ X : SSet.{u}) :
    iterIhomSwapHom K₁ K₂ X ≫ iterIhomSwapHom K₂ K₁ X =
      𝟙 ((ihom K₁).obj ((ihom K₂).obj X)) := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left]
  let f := iterIhomSwapHom K₁ K₂ X
  have hsw2 : MonoidalClosed.uncurry (MonoidalClosed.uncurry (iterIhomSwapHom K₂ K₁ X)) =
      (α_ K₂ K₁ _).inv ≫ (β_ K₂ K₁).hom ▷ _ ≫ (α_ K₁ K₂ _).hom ≫
        K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X := by
    dsimp only [iterIhomSwapHom]
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rw [hsw2]
  have hL :
      K₂ ◁ (K₁ ◁ f) ≫
        (α_ K₂ K₁ ((ihom K₂).obj ((ihom K₁).obj X))).inv ≫
          (β_ K₂ K₁).hom ▷ ((ihom K₂).obj ((ihom K₁).obj X)) ≫
          (α_ K₁ K₂ ((ihom K₂).obj ((ihom K₁).obj X))).hom ≫
          K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫
          (ihom.ev K₁).app X =
      K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    have hu : K₁ ◁ (K₂ ◁ f) ≫ K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X =
        (α_ K₁ K₂ _).inv ≫ (β_ K₁ K₂).hom ▷ _ ≫ (α_ K₂ K₁ _).hom ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
      dsimp only [f]
      simpa [MonoidalClosed.uncurry_eq] using
        (show MonoidalClosed.uncurry (MonoidalClosed.uncurry (iterIhomSwapHom K₁ K₂ X)) = _ by
          dsimp only [iterIhomSwapHom]
          rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry])
    rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right K₂ K₁ f,
      Category.assoc, ← Category.assoc ((K₂ ⊗ K₁) ◁ f),
      MonoidalCategory.whisker_exchange (β_ K₂ K₁).hom f, Category.assoc,
      ← Category.assoc ((K₁ ⊗ K₂) ◁ f), MonoidalCategory.associator_naturality_right K₁ K₂ f,
      Category.assoc, ← Category.assoc (K₁ ◁ (K₂ ◁ f)), Category.assoc (K₁ ◁ (K₂ ◁ f)), hu]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  simpa [MonoidalClosed.uncurry_eq] using hL

/-- Strict currying swap isomorphism `(ihom K₁).obj ((ihom K₂).obj X) ≅ (ihom K₂).obj ((ihom K₁).obj X)`. -/
def iterIhomSwapIso (K₁ K₂ X : SSet.{u}) :
    ((ihom K₁).obj ((ihom K₂).obj X)) ≅ ((ihom K₂).obj ((ihom K₁).obj X)) :=
  { hom := iterIhomSwapHom K₁ K₂ X
    inv := iterIhomSwapHom K₂ K₁ X
    hom_inv_id := iterIhomSwapHom_comp_swap K₁ K₂ X
    inv_hom_id := iterIhomSwapHom_comp_swap K₂ K₁ X }

private lemma ihom_edgeIsEquivalence_of_pointwise_iter {K : SSet.{u}} [SSet.Quasicategory K]
    {Q : SSet.QCat.{u}} {v₀ v₁ : (ihom K).obj Q.obj _⦋0⦌}
    (e : SSet.Edge v₀ v₁)
    (h : ∀ k : K _⦋0⦌, EdgeIsEquivalence (e.map (internalHomEvaluationAtVertex K Q.obj k))) :
    EdgeIsEquivalence e := by
  let KQ : SSet.QCat.{u} := ⟨K, inferInstance⟩
  let f : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₀))
  let g : KQ ⟶ Q := ObjectProperty.homMk
    (MonoidalClosed.uncurry' ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₁))
  have hf : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom) = v₀ := by
    change SSet.unitHomEquiv ((ihom K).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₀))) = v₀
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  have hg : SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom) = v₁ := by
    change SSet.unitHomEquiv ((ihom K).obj Q.obj)
      (MonoidalClosed.curry' (MonoidalClosed.uncurry'
        ((SSet.unitHomEquiv ((ihom K).obj Q.obj)).symm v₁))) = v₁
    rw [MonoidalClosed.curry'_uncurry', Equiv.apply_symm_apply]
  let e' : SSet.Edge (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom KQ.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)) :=
    SSet.Edge.mk e.edge (e.src_eq.trans hf.symm) (e.tgt_eq.trans hg.symm)
  have he' : EdgeIsEquivalence e' := (internalHomEdge_isEquivalence_iff_pointwise e').2 (fun k ↦ by
    refine edgeIsEquivalence_of_edge_eq _ (e.map (internalHomEvaluationAtVertex K Q.obj k)) ?_ (h k)
    have hcast : ∀ {x₀ x₁ y₀ y₁ : Q.obj _⦋0⦌} (h₀ : x₀ = y₀) (h₁ : x₁ = y₁)
        (ed : SSet.Edge y₀ y₁), (SSet.Edge.castEndpoints h₀ h₁ ed).edge = ed.edge := by
      intro _ _ _ _ h₀ h₁ _; subst h₀ h₁; rfl
    exact hcast _ _ _)
  exact edgeIsEquivalence_of_edge_eq _ e' rfl he'

private lemma edgeIsEquivalence_mk'_of_eq_iter {X : SSet.{u}} [SSet.Quasicategory X]
    {e₁ e₂ : X _⦋1⦌} (heq : e₁ = e₂)
    (h : EdgeIsEquivalence (SSet.Edge.mk' e₂)) :
    EdgeIsEquivalence (SSet.Edge.mk' e₁) := by
  subst heq; exact h

private lemma edgeIsEquivalence_mk'_map_iter {X Y : SSet.{u}}
    [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (f : X ⟶ Y) {e : X _⦋1⦌}
    (h : EdgeIsEquivalence (SSet.Edge.mk' e)) :
    EdgeIsEquivalence (SSet.Edge.mk' (f.app (op ⦋1⦌) e)) :=
  edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e).map f) rfl (h.map f)

private lemma iterIhomSwapIso_hom_comp_eval_eval (K₁ K₂ X : SSet.{u})
    (k₁ : K₁ _⦋0⦌) (k₂ : K₂ _⦋0⦌) :
    (iterIhomSwapIso K₁ K₂ X).hom ≫
        internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k₂ ≫
        internalHomEvaluationAtVertex K₁ X k₁ =
      internalHomEvaluationAtVertex K₁ ((ihom K₂).obj X) k₁ ≫
        internalHomEvaluationAtVertex K₂ X k₂ := by
  let Y := (ihom K₁).obj ((ihom K₂).obj X)
  let f := iterIhomSwapHom K₁ K₂ X
  let u₁ : (𝟙_ SSet.{u}) ⟶ K₁ := (SSet.unitHomEquiv K₁).symm k₁
  let u₂ : (𝟙_ SSet.{u}) ⟶ K₂ := (SSet.unitHomEquiv K₂).symm k₂
  have hsw : K₁ ◁ (K₂ ◁ f) ≫ K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X =
      (α_ K₁ K₂ Y).inv ≫ (β_ K₁ K₂).hom ▷ Y ≫ (α_ K₂ K₁ Y).hom ≫
        K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    simpa [MonoidalClosed.uncurry_eq] using
      (show MonoidalClosed.uncurry (MonoidalClosed.uncurry f) = _ by
        dsimp only [f, iterIhomSwapHom]
        rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry])
  have hL : f ≫ internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k₂ =
      (λ_ Y).inv ≫ u₂ ▷ Y ≫ K₂ ◁ f ≫ (ihom.ev K₂).app ((ihom K₁).obj X) := by
    change f ≫ (λ_ ((ihom K₂).obj ((ihom K₁).obj X))).inv ≫
        u₂ ▷ ((ihom K₂).obj ((ihom K₁).obj X)) ≫ (ihom.ev K₂).app ((ihom K₁).obj X) = _
    rw [← Category.assoc,
      MonoidalCategory.leftUnitor_inv_naturality f, Category.assoc,
      ← Category.assoc ((𝟙_ SSet.{u}) ◁ f),
      MonoidalCategory.whisker_exchange u₂ f, Category.assoc]
  have hLHS :
      (iterIhomSwapIso K₁ K₂ X).hom ≫
          internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k₂ ≫
          internalHomEvaluationAtVertex K₁ X k₁ =
      (λ_ Y).inv ≫ u₁ ▷ Y ≫ K₁ ◁ ((λ_ Y).inv ≫ u₂ ▷ Y) ≫
        (K₁ ◁ (K₂ ◁ f) ≫ K₁ ◁ (ihom.ev K₂).app ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X) := by
    change (f ≫ internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k₂) ≫
      internalHomEvaluationAtVertex K₁ X k₁ = _
    let g := f ≫ internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k₂
    change g ≫ (λ_ ((ihom K₁).obj X)).inv ≫ u₁ ▷ ((ihom K₁).obj X) ≫ (ihom.ev K₁).app X = _
    rw [← Category.assoc,
      MonoidalCategory.leftUnitor_inv_naturality g, Category.assoc,
      ← Category.assoc ((𝟙_ SSet.{u}) ◁ g),
      MonoidalCategory.whisker_exchange u₁ g, Category.assoc]
    dsimp only [g]
    rw [hL]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]; rfl
  have hRHS :
      internalHomEvaluationAtVertex K₁ ((ihom K₂).obj X) k₁ ≫
          internalHomEvaluationAtVertex K₂ X k₂ =
      (λ_ Y).inv ≫ u₂ ▷ Y ≫ K₂ ◁ ((λ_ Y).inv ≫ u₁ ▷ Y) ≫
        K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
    let g := internalHomEvaluationAtVertex K₁ ((ihom K₂).obj X) k₁
    change g ≫ (λ_ ((ihom K₂).obj X)).inv ≫ u₂ ▷ ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X = _
    rw [← Category.assoc,
      MonoidalCategory.leftUnitor_inv_naturality g, Category.assoc,
      ← Category.assoc ((𝟙_ SSet.{u}) ◁ g),
      MonoidalCategory.whisker_exchange u₂ g, Category.assoc]
    have hg : g = (λ_ Y).inv ≫ u₁ ▷ Y ≫ (ihom.ev K₁).app ((ihom K₂).obj X) := rfl
    rw [hg]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]; rfl
  have hpre : (λ_ Y).inv ≫ u₁ ▷ Y ≫ K₁ ◁ ((λ_ Y).inv ≫ u₂ ▷ Y) ≫
      (α_ K₁ K₂ Y).inv ≫ (β_ K₁ K₂).hom ▷ Y ≫ (α_ K₂ K₁ Y).hom =
      (λ_ Y).inv ≫ u₂ ▷ Y ≫ K₂ ◁ ((λ_ Y).inv ≫ u₁ ▷ Y) := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro y
    rfl
  calc
    (iterIhomSwapIso K₁ K₂ X).hom ≫
        internalHomEvaluationAtVertex K₂ ((ihom K₁).obj X) k₂ ≫
        internalHomEvaluationAtVertex K₁ X k₁
        = (λ_ Y).inv ≫ u₁ ▷ Y ≫ K₁ ◁ ((λ_ Y).inv ≫ u₂ ▷ Y) ≫
          ((α_ K₁ K₂ Y).inv ≫ (β_ K₁ K₂).hom ▷ Y ≫ (α_ K₂ K₁ Y).hom ≫
            K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X) := by
          rw [hLHS, hsw]
    _ = ((λ_ Y).inv ≫ u₁ ▷ Y ≫ K₁ ◁ ((λ_ Y).inv ≫ u₂ ▷ Y) ≫
          (α_ K₁ K₂ Y).inv ≫ (β_ K₁ K₂).hom ▷ Y ≫ (α_ K₂ K₁ Y).hom) ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
          simp only [Category.assoc]
    _ = (λ_ Y).inv ≫ u₂ ▷ Y ≫ K₂ ◁ ((λ_ Y).inv ≫ u₁ ▷ Y) ≫
          K₂ ◁ (ihom.ev K₁).app ((ihom K₂).obj X) ≫ (ihom.ev K₂).app X := by
          rw [hpre]; simp only [Category.assoc]
    _ = _ := hRHS.symm

private lemma iterIhomSwapIso_hom_naturality_fst_iter {K₁ K₁' : SSet.{u}} (v : K₁ ⟶ K₁')
    (K₂ X : SSet.{u}) :
    (iterIhomSwapIso K₁' K₂ X).hom ≫ (ihom K₂).map (internalHomPrecomp v X) =
      internalHomPrecomp v ((ihom K₂).obj X) ≫ (iterIhomSwapIso K₁ K₂ X).hom := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  dsimp only [iterIhomSwapIso, iterIhomSwapHom, internalHomPrecomp]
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
      dsimp only [c]; simp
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

private lemma ihom_map_comp_eval (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map f ≫ internalHomEvaluationAtVertex K Y k =
      internalHomEvaluationAtVertex K X k ≫ f := by
  change (ihom K).map f ≫ (λ_ ((ihom K).obj Y)).inv ≫
      (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj Y) ≫ (ihom.ev K).app Y =
    ((λ_ ((ihom K).obj X)).inv ≫
      (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj X) ≫ (ihom.ev K).app X) ≫ f
  have h1 : (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj X) ≫ K ◁ (ihom K).map f =
      (𝟙_ SSet) ◁ (ihom K).map f ≫ (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj Y) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  have h2 : (λ_ ((ihom K).obj X)).inv ≫ (𝟙_ SSet) ◁ (ihom K).map f =
      (ihom K).map f ≫ (λ_ ((ihom K).obj Y)).inv :=
    (MonoidalCategory.leftUnitor_inv_naturality ((ihom K).map f)).symm
  have hev : K ◁ (ihom K).map f ≫ (ihom.ev K).app Y = (ihom.ev K).app X ≫ f :=
    (ihom.ev K).naturality f
  calc
    (ihom K).map f ≫ (λ_ ((ihom K).obj Y)).inv ≫
        (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj Y) ≫ (ihom.ev K).app Y
        = (λ_ ((ihom K).obj X)).inv ≫ (𝟙_ SSet) ◁ (ihom K).map f ≫
            (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj Y) ≫ (ihom.ev K).app Y := by
          rw [← Category.assoc, ← h2, Category.assoc]
    _ = (λ_ ((ihom K).obj X)).inv ≫ (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj X) ≫
          K ◁ (ihom K).map f ≫ (ihom.ev K).app Y := by
          rw [← Category.assoc ((𝟙_ SSet) ◁ _), ← h1, Category.assoc]
    _ = (λ_ ((ihom K).obj X)).inv ≫ (SSet.unitHomEquiv K).symm k ▷ ((ihom K).obj X) ≫
          (ihom.ev K).app X ≫ f := by
          rw [hev]
    _ = _ := by simp only [Category.assoc]

/-- **`domIso` preserves and reflects pointwise markings**:
`(iterArrowVertexBaseChangePostcompIso K v ell).domIso` identifies
`pointwiseEdgeMarking Δ[1] (pointwiseEdgeMarking K W)` with
`pointwiseEdgeMarking K (pointwiseEdgeMarking Δ[1] W)`. -/
private lemma iterIhomSwapIso_hom_naturality_obj (K₁ K₂ : SSet.{u}) {X Y : SSet.{u}}
    (f : X ⟶ Y) :
    (iterIhomSwapIso K₁ K₂ X).hom ≫ (ihom K₂).map ((ihom K₁).map f) =
      (ihom K₁).map ((ihom K₂).map f) ≫ (iterIhomSwapIso K₁ K₂ Y).hom := by
  apply MonoidalClosed.uncurry_injective
  apply MonoidalClosed.uncurry_injective
  dsimp only [iterIhomSwapIso, iterIhomSwapHom]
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

private lemma internalHomPrecomp_id_iter (K X : SSet.{u}) :
    internalHomPrecomp (𝟙 K) X = 𝟙 ((ihom K).obj X) := by
  unfold internalHomPrecomp; simp

/-- Strict isomorphism conjugating `arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)`
to `functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)`. -/
structure IterArrowVertexBaseChangePostcompIso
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

/-- Construction of `IterArrowVertexBaseChangePostcompIso` via `iterIhomSwapIso` and right-adjoint
preservation of pullbacks by `(ihom K).obj`. -/
noncomputable def iterArrowVertexBaseChangePostcompIso
    (K : SSet.{u}) (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) :
    IterArrowVertexBaseChangePostcompIso K v ell := by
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
    dsimp only [r0]; rw [internalHomPrecomp_id_iter, Category.comp_id]
  have hr0K_eq : r0K = (ihom (Δ[0] : SSet.{u})).map ((ihom K).map ell.hom) := by
    dsimp only [r0K]; rw [internalHomPrecomp_id_iter, Category.comp_id]
  let eA0 := iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj
  let eL0 := iterIhomSwapIso (Δ[0] : SSet.{u}) K L.obj
  let eA1 := iterIhomSwapIso (Δ[1] : SSet.{u}) K A.obj
  let eL1 := iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj
  let cK : PullbackCone ((ihom K).map r0) ((ihom K).map pL) :=
    PullbackCone.mk
      ((ihom K).map (pullback.fst r0 pL))
      ((ihom K).map (pullback.snd r0 pL))
      (by rw [← Functor.map_comp, pullback.condition, Functor.map_comp])
  have hpbK : IsLimit cK :=
    isLimitPullbackConeMapOfIsLimit (ihom K) _ (pullbackIsPullback r0 pL)
  have hsq_r0 : eA0.hom ≫ (ihom K).map r0 = r0K ≫ eL0.hom := by
    rw [hr0_eq, hr0K_eq]
    exact iterIhomSwapIso_hom_naturality_obj (Δ[0] : SSet.{u}) K ell.hom
  have hsq_pL : eL1.hom ≫ (ihom K).map pL = pLK ≫ eL0.hom :=
    iterIhomSwapIso_hom_naturality_fst_iter v K L.obj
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
    exact (iterIhomSwapIso_hom_naturality_fst_iter v K A.obj).symm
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
      internalHomPrecomp_id_iter, internalHomPrecomp_id_iter, Category.id_comp, Category.id_comp]
    exact (iterIhomSwapIso_hom_naturality_obj (Δ[1] : SSet.{u}) K ell.hom).symm

theorem iterArrowVertexBaseChangePostcompIso_domIso_pointwiseMarking
    (K : SSet.{u}) (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (e : ((ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj A.obj)) _⦋1⦌) :
    (pointwiseEdgeMarking (Δ[1] : SSet.{u}) (pointwiseEdgeMarking K W)).marked e ↔
      (pointwiseEdgeMarking K (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)).marked
        ((iterArrowVertexBaseChangePostcompIso K v ell).domIso.hom.app (op ⦋1⦌) e) := by
  have hdom : (iterArrowVertexBaseChangePostcompIso K v ell).domIso =
      iterIhomSwapIso (Δ[1] : SSet.{u}) K A.obj := rfl
  rw [hdom]
  constructor
  · intro he k i
    have hcomm := iterIhomSwapIso_hom_comp_eval_eval (Δ[1] : SSet.{u}) K A.obj i k
    have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) hcomm) e
    change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj i).app (op ⦋1⦌)
        ((internalHomEvaluationAtVertex K ((ihom (Δ[1] : SSet.{u})).obj A.obj) k).app (op ⦋1⦌)
          ((iterIhomSwapIso (Δ[1] : SSet.{u}) K A.obj).hom.app (op ⦋1⦌) e)) =
      (internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌)
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) ((ihom K).obj A.obj) i).app (op ⦋1⦌) e)
      at happ
    rw [happ]
    exact he i k
  · intro he i k
    have hcomm := iterIhomSwapIso_hom_comp_eval_eval (Δ[1] : SSet.{u}) K A.obj i k
    have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) hcomm) e
    change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj i).app (op ⦋1⦌)
        ((internalHomEvaluationAtVertex K ((ihom (Δ[1] : SSet.{u})).obj A.obj) k).app (op ⦋1⦌)
          ((iterIhomSwapIso (Δ[1] : SSet.{u}) K A.obj).hom.app (op ⦋1⦌) e)) =
      (internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌)
        ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) ((ihom K).obj A.obj) i).app (op ⦋1⦌) e)
      at happ
    rw [← happ]
    exact he k i

/-- **`domIso` preserves and reflects `arrowVerticalEdgeMarking`**:
for a quasicategory `K`, `(iterArrowVertexBaseChangePostcompIso K v ell).domIso` identifies
`arrowVerticalEdgeMarking v (pointwiseEdgeMarking K W)` with
`pointwiseEdgeMarking K (arrowVerticalEdgeMarking v W)`. -/
theorem iterArrowVertexBaseChangePostcompIso_domIso_verticalMarking
    (K : SSet.{u}) [SSet.Quasicategory K]
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (e : ((ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj A.obj)) _⦋1⦌) :
    (arrowVerticalEdgeMarking (A := functorQCat K A (canonicalFunctorQuasicategory K A))
      v (pointwiseEdgeMarking K W)).marked e ↔
      (pointwiseEdgeMarking K (arrowVerticalEdgeMarking v W)).marked
        ((iterArrowVertexBaseChangePostcompIso K v ell).domIso.hom.app (op ⦋1⦌) e) := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory ((ihom K).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj ((ihom K).obj A.obj)) :=
    quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom K).obj ((ihom (Δ[0] : SSet.{u})).obj A.obj)) :=
    quasicategory_ihom
  have _ : SSet.Quasicategory (functorQCat K A (canonicalFunctorQuasicategory K A)).obj :=
    (functorQCat K A (canonicalFunctorQuasicategory K A)).property
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj
      (functorQCat K A (canonicalFunctorQuasicategory K A)).obj) :=
    quasicategory_ihom
  have hdom : (iterArrowVertexBaseChangePostcompIso K v ell).domIso =
      iterIhomSwapIso (Δ[1] : SSet.{u}) K A.obj := rfl
  have hnat := iterIhomSwapIso_hom_naturality_fst_iter v K A.obj
  have heval : ∀ k : K _⦋0⦌,
      (iterIhomSwapIso (Δ[1] : SSet.{u}) K A.obj).hom ≫
          internalHomEvaluationAtVertex K ((ihom (Δ[1] : SSet.{u})).obj A.obj) k ≫
          internalHomPrecomp v A.obj =
        internalHomPrecomp v ((ihom K).obj A.obj) ≫
          (iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj).hom ≫
          internalHomEvaluationAtVertex K ((ihom (Δ[0] : SSet.{u})).obj A.obj) k := by
    intro k
    rw [← ihom_map_comp_eval K (internalHomPrecomp v A.obj) k, ← Category.assoc, hnat,
      Category.assoc]
  constructor
  · intro ⟨hpt, heqv⟩ k
    have hpt' := (iterArrowVertexBaseChangePostcompIso_domIso_pointwiseMarking K v W ell e).1 hpt k
    refine ⟨hpt', ?_⟩
    have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) (heval k)) e
    rw [hdom]
    refine edgeIsEquivalence_mk'_of_eq_iter happ ?_
    exact edgeIsEquivalence_mk'_map_iter
      ((iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj).hom ≫
        internalHomEvaluationAtVertex K ((ihom (Δ[0] : SSet.{u})).obj A.obj) k) heqv
  · intro h
    have hpt : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) (pointwiseEdgeMarking K W)).marked e :=
      (iterArrowVertexBaseChangePostcompIso_domIso_pointwiseMarking K v W ell e).2 (fun k ↦ (h k).1)
    refine ⟨hpt, ?_⟩
    let Q0 : SSet.QCat.{u} := ⟨(ihom (Δ[0] : SSet.{u})).obj A.obj, inferInstance⟩
    let eSw : ((ihom K).obj Q0.obj) _⦋1⦌ :=
      (iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj).hom.app (op ⦋1⦌)
        ((internalHomPrecomp v ((ihom K).obj A.obj)).app (op ⦋1⦌) e)
    have hSw_eqv : EdgeIsEquivalence (SSet.Edge.mk' eSw) := by
      refine ihom_edgeIsEquivalence_of_pointwise_iter (Q := Q0) (SSet.Edge.mk' eSw) (fun k ↦ ?_)
      have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) (heval k)) e
      refine edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk'
        ((internalHomPrecomp v A.obj).app (op ⦋1⦌)
          ((internalHomEvaluationAtVertex K ((ihom (Δ[1] : SSet.{u})).obj A.obj) k).app (op ⦋1⦌)
            ((iterArrowVertexBaseChangePostcompIso K v ell).domIso.hom.app (op ⦋1⦌) e))))
        ?_ (h k).2
      rw [hdom]
      exact happ.symm
    have hback : (internalHomPrecomp v ((ihom K).obj A.obj)).app (op ⦋1⦌) e =
        (iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj).inv.app (op ⦋1⦌) eSw := by
      dsimp only [eSw]
      have hid := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌))
        (iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj).hom_inv_id)
        ((internalHomPrecomp v ((ihom K).obj A.obj)).app (op ⦋1⦌) e)
      exact hid.symm
    exact edgeIsEquivalence_mk'_of_eq_iter hback
      (edgeIsEquivalence_mk'_map_iter (iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj).inv hSw_eqv)

/-- **`codIso` preserves and reflects `arrowVertexBaseChangeEdgeMarking`**:
for a quasicategory `K`, `(iterArrowVertexBaseChangePostcompIso K v ell).codIso` identifies
`arrowVertexBaseChangeEdgeMarking v (pointwiseEdgeMarking K W) (functorQCatPostcomp K ell)` with
`pointwiseEdgeMarking K (arrowVertexBaseChangeEdgeMarking v W ell)`. -/
theorem iterArrowVertexBaseChangePostcompIso_codIso_baseChangeMarking
    (K : SSet.{u}) [SSet.Quasicategory K]
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (e : (arrowVertexBaseChangeQCat v (functorQCatPostcomp K ell)).obj _⦋1⦌) :
    (arrowVertexBaseChangeEdgeMarking v (pointwiseEdgeMarking K W)
      (functorQCatPostcomp K ell)).marked e ↔
      (pointwiseEdgeMarking K (arrowVertexBaseChangeEdgeMarking v W ell)).marked
        ((iterArrowVertexBaseChangePostcompIso K v ell).codIso.hom.app (op ⦋1⦌) e) := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj L.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj ((ihom K).obj L.obj)) :=
    quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom K).obj ((ihom (Δ[1] : SSet.{u})).obj L.obj)) :=
    quasicategory_ihom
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
  let iso := iterArrowVertexBaseChangePostcompIso K v ell
  let codHom : pullback r0K pLK ⟶
      (ihom K).obj (pullback r0 pL) := iso.codIso.hom
  have hfst : codHom ≫ (ihom K).map (pullback.fst r0 pL) =
      pullback.fst r0K pLK ≫ (iterIhomSwapIso (Δ[0] : SSet.{u}) K A.obj).hom := by
    dsimp only [codHom, iso, iterArrowVertexBaseChangePostcompIso]
    exact (isLimitPullbackConeMapOfIsLimit (ihom K) _ (pullbackIsPullback r0 pL)).fac _
      WalkingCospan.left
  have hsnd : codHom ≫ (ihom K).map (pullback.snd r0 pL) =
      pullback.snd r0K pLK ≫ (iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj).hom := by
    dsimp only [codHom, iso, iterArrowVertexBaseChangePostcompIso]
    exact (isLimitPullbackConeMapOfIsLimit (ihom K) _ (pullbackIsPullback r0 pL)).fac _
      WalkingCospan.right
  have hfst_eval : ∀ (k : K _⦋0⦌) (z : (Δ[0] : SSet.{u}) _⦋0⦌),
      iso.codIso.hom ≫
          internalHomEvaluationAtVertex K (arrowVertexBaseChangeQCat v ell).obj k ≫
          pullback.fst r0 pL ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj z =
        pullback.fst r0K pLK ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) ((ihom K).obj A.obj) z ≫
          internalHomEvaluationAtVertex K A.obj k := by
    intro k z
    change codHom ≫ (internalHomEvaluationAtVertex K (pullback r0 pL) k ≫
        pullback.fst r0 pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj z = _
    rw [← ihom_map_comp_eval K (pullback.fst r0 pL) k]
    simp only [← Category.assoc]
    rw [hfst]
    simp only [Category.assoc]
    rw [iterIhomSwapIso_hom_comp_eval_eval (Δ[0] : SSet.{u}) K A.obj z k]
  have hsnd_eval : ∀ (k : K _⦋0⦌),
      iso.codIso.hom ≫
          internalHomEvaluationAtVertex K (arrowVertexBaseChangeQCat v ell).obj k ≫
          pullback.snd r0 pL =
        pullback.snd r0K pLK ≫
          (iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj).hom ≫
          internalHomEvaluationAtVertex K ((ihom (Δ[1] : SSet.{u})).obj L.obj) k := by
    intro k
    change codHom ≫ (internalHomEvaluationAtVertex K (pullback r0 pL) k ≫
        pullback.snd r0 pL) = _
    rw [
      ← ihom_map_comp_eval K (pullback.snd r0 pL) k,
      ← Category.assoc codHom, hsnd, Category.assoc]
  constructor
  · intro ⟨h1, h2⟩ k
    refine ⟨fun z ↦ ?_, ?_⟩
    · have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) (hfst_eval k z)) e
      change (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj z).app (op ⦋1⦌)
          ((pullback.fst r0 pL).app (op ⦋1⦌)
            ((internalHomEvaluationAtVertex K (arrowVertexBaseChangeQCat v ell).obj k).app (op ⦋1⦌)
              (iso.codIso.hom.app (op ⦋1⦌) e))) =
        (internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌)
          ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) ((ihom K).obj A.obj) z).app (op ⦋1⦌)
            ((pullback.fst r0K pLK).app (op ⦋1⦌) e)) at happ
      rw [happ]
      exact h1 z k
    · have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) (hsnd_eval k)) e
      have heqv2 : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd r0K pLK).app (op ⦋1⦌) e)) :=
        edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e).map (pullback.snd r0K pLK)) rfl h2
      have hmap := edgeIsEquivalence_mk'_map_iter
        ((iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj).hom ≫
          internalHomEvaluationAtVertex K ((ihom (Δ[1] : SSet.{u})).obj L.obj) k) heqv2
      refine edgeIsEquivalence_of_edge_eq _
        (SSet.Edge.mk' ((pullback.snd r0 pL).app (op ⦋1⦌)
          ((internalHomEvaluationAtVertex K (arrowVertexBaseChangeQCat v ell).obj k).app (op ⦋1⦌)
            (iso.codIso.hom.app (op ⦋1⦌) e)))) rfl ?_
      exact edgeIsEquivalence_mk'_of_eq_iter happ hmap
  · intro h
    refine ⟨fun z k ↦ ?_, ?_⟩
    · have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) (hfst_eval k z)) e
      change (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj z).app (op ⦋1⦌)
          ((pullback.fst r0 pL).app (op ⦋1⦌)
            ((internalHomEvaluationAtVertex K (arrowVertexBaseChangeQCat v ell).obj k).app (op ⦋1⦌)
              (iso.codIso.hom.app (op ⦋1⦌) e))) =
        (internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌)
          ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) ((ihom K).obj A.obj) z).app (op ⦋1⦌)
            ((pullback.fst r0K pLK).app (op ⦋1⦌) e)) at happ
      change W.marked ((internalHomEvaluationAtVertex K A.obj k).app (op ⦋1⦌)
          ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) ((ihom K).obj A.obj) z).app (op ⦋1⦌)
            ((pullback.fst r0K pLK).app (op ⦋1⦌) e)))
      rw [← happ]
      exact (h k).1 z
    · let QL1 : SSet.QCat.{u} := ⟨(ihom (Δ[1] : SSet.{u})).obj L.obj, inferInstance⟩
      let eSw : ((ihom K).obj QL1.obj) _⦋1⦌ :=
        (iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj).hom.app (op ⦋1⦌)
          ((pullback.snd r0K pLK).app (op ⦋1⦌) e)
      have hSw_eqv : EdgeIsEquivalence (SSet.Edge.mk' eSw) := by
        refine ihom_edgeIsEquivalence_of_pointwise_iter (Q := QL1) (SSet.Edge.mk' eSw) (fun k ↦ ?_)
        have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) (hsnd_eval k)) e
        refine edgeIsEquivalence_of_edge_eq _
          (((SSet.Edge.mk'
            ((internalHomEvaluationAtVertex K (arrowVertexBaseChangeQCat v ell).obj k).app (op ⦋1⦌)
              (iso.codIso.hom.app (op ⦋1⦌) e))).map (pullback.snd r0 pL)))
          ?_ (h k).2
        exact happ.symm
      have hback : (pullback.snd r0K pLK).app (op ⦋1⦌) e =
          (iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj).inv.app (op ⦋1⦌) eSw := by
        dsimp only [eSw]
        have hid := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌))
          (iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj).hom_inv_id)
          ((pullback.snd r0K pLK).app (op ⦋1⦌) e)
        exact hid.symm
      have _ : SSet.Quasicategory (functorQCat K L (canonicalFunctorQuasicategory K L)).obj :=
        (functorQCat K L (canonicalFunctorQuasicategory K L)).property
      have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj
        (functorQCat K L (canonicalFunctorQuasicategory K L)).obj) := quasicategory_ihom
      refine edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' ((pullback.snd r0K pLK).app (op ⦋1⦌) e))
        rfl ?_
      exact edgeIsEquivalence_mk'_of_eq_iter hback
        (edgeIsEquivalence_mk'_map_iter (iterIhomSwapIso (Δ[1] : SSet.{u}) K L.obj).inv hSw_eqv)

private lemma isBicategoricalEquivalence_of_iso_iter {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    IsBicategoricalEquivalence e.hom := by
  let (A B : SSet.QCat.{u}) : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id), rfl⟩

/-- Conjugation of `IsWLocalizationEquivalence` along a strict isomorphism of marked
quasicategories. -/
private lemma isWLocalizationEquivalence_of_marked_iso
    {X₁ Y₁ X₂ Y₂ : SSet.QCat.{u}}
    {WX₁ : EdgeMarking X₁.obj} {WY₁ : EdgeMarking Y₁.obj}
    {WX₂ : EdgeMarking X₂.obj} {WY₂ : EdgeMarking Y₂.obj}
    {f₁ : X₁.obj ⟶ Y₁.obj} {f₂ : X₂.obj ⟶ Y₂.obj}
    (hf₁ : ∀ e, WX₁.marked e → WY₁.marked (f₁.app (op ⦋1⦌) e))
    (hf₂ : ∀ e, WX₂.marked e → WY₂.marked (f₂.app (op ⦋1⦌) e))
    (eX : X₁.obj ≅ X₂.obj) (eY : Y₁.obj ≅ Y₂.obj)
    (hcomm : f₁ ≫ eY.hom = eX.hom ≫ f₂)
    (hWX_hom : ∀ e, WX₁.marked e → WX₂.marked (eX.hom.app (op ⦋1⦌) e))
    (hWX_inv : ∀ e, WX₂.marked e → WX₁.marked (eX.inv.app (op ⦋1⦌) e))
    (hWY_hom : ∀ e, WY₁.marked e → WY₂.marked (eY.hom.app (op ⦋1⦌) e))
    (hWY_inv : ∀ e, WY₂.marked e → WY₁.marked (eY.inv.app (op ⦋1⦌) e))
    (h₂ : IsWLocalizationEquivalence WX₂ WY₂ f₂ hf₂) :
    IsWLocalizationEquivalence WX₁ WY₁ f₁ hf₁ := by
  intro Q
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory (relativeInternalHom WX₁ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WX₁
  have _ : SSet.Quasicategory (relativeInternalHom WY₁ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WY₁
  have _ : SSet.Quasicategory (relativeInternalHom WX₂ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WX₂
  have _ : SSet.Quasicategory (relativeInternalHom WY₂ Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WY₂
  let isoX : relativeInternalHomQCat WX₂ Q.obj inferInstance ≅
      relativeInternalHomQCat WX₁ Q.obj inferInstance :=
    { hom := relativeInternalHomPrecompQCatOfMarking eX.hom hWX_hom Q
      inv := relativeInternalHomPrecompQCatOfMarking eX.inv hWX_inv Q
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WX₂ Q.obj).ι).1
        change (relativeInternalHomPrecompOfMarking eX.hom hWX_hom Q ≫
          relativeInternalHomPrecompOfMarking eX.inv hWX_inv Q) ≫
          (relativeInternalHom WX₂ Q.obj).ι = 𝟙 _ ≫ (relativeInternalHom WX₂ Q.obj).ι
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
          relativeInternalHomPrecompOfMarking_comp_ι_assoc, internalHomPrecomp_comp,
          eX.inv_hom_id, internalHomPrecomp_id_iter, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WX₁ Q.obj).ι).1
        change (relativeInternalHomPrecompOfMarking eX.inv hWX_inv Q ≫
          relativeInternalHomPrecompOfMarking eX.hom hWX_hom Q) ≫
          (relativeInternalHom WX₁ Q.obj).ι = 𝟙 _ ≫ (relativeInternalHom WX₁ Q.obj).ι
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
          relativeInternalHomPrecompOfMarking_comp_ι_assoc, internalHomPrecomp_comp,
          eX.hom_inv_id, internalHomPrecomp_id_iter, Category.comp_id, Category.id_comp] }
  let isoY : relativeInternalHomQCat WY₂ Q.obj inferInstance ≅
      relativeInternalHomQCat WY₁ Q.obj inferInstance :=
    { hom := relativeInternalHomPrecompQCatOfMarking eY.hom hWY_hom Q
      inv := relativeInternalHomPrecompQCatOfMarking eY.inv hWY_inv Q
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WY₂ Q.obj).ι).1
        change (relativeInternalHomPrecompOfMarking eY.hom hWY_hom Q ≫
          relativeInternalHomPrecompOfMarking eY.inv hWY_inv Q) ≫
          (relativeInternalHom WY₂ Q.obj).ι = 𝟙 _ ≫ (relativeInternalHom WY₂ Q.obj).ι
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
          relativeInternalHomPrecompOfMarking_comp_ι_assoc, internalHomPrecomp_comp,
          eY.inv_hom_id, internalHomPrecomp_id_iter, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        apply (cancel_mono (relativeInternalHom WY₁ Q.obj).ι).1
        change (relativeInternalHomPrecompOfMarking eY.inv hWY_inv Q ≫
          relativeInternalHomPrecompOfMarking eY.hom hWY_hom Q) ≫
          (relativeInternalHom WY₁ Q.obj).ι = 𝟙 _ ≫ (relativeInternalHom WY₁ Q.obj).ι
        rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
          relativeInternalHomPrecompOfMarking_comp_ι_assoc, internalHomPrecomp_comp,
          eY.hom_inv_id, internalHomPrecomp_id_iter, Category.comp_id, Category.id_comp] }
  have hsq : relativeInternalHomPrecompQCatOfMarking f₁ hf₁ Q =
      isoY.inv ≫ relativeInternalHomPrecompQCatOfMarking f₂ hf₂ Q ≫ isoX.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WX₁ Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking f₁ hf₁ Q ≫ (relativeInternalHom WX₁ Q.obj).ι =
      (relativeInternalHomPrecompOfMarking eY.inv hWY_inv Q ≫
        relativeInternalHomPrecompOfMarking f₂ hf₂ Q ≫
        relativeInternalHomPrecompOfMarking eX.hom hWX_hom Q) ≫
      (relativeInternalHom WX₁ Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, Category.assoc, Category.assoc,
      relativeInternalHomPrecompOfMarking_comp_ι,
      relativeInternalHomPrecompOfMarking_comp_ι_assoc,
      relativeInternalHomPrecompOfMarking_comp_ι_assoc,
      internalHomPrecomp_comp, internalHomPrecomp_comp,
      ← hcomm, Category.assoc, eY.hom_inv_id, Category.comp_id]
  rw [hsq]
  have hIsoY : IsBicategoricalEquivalence isoY.inv :=
    isBicategoricalEquivalence_of_iso_iter isoY.symm
  have hIsoX : IsBicategoricalEquivalence isoX.hom :=
    isBicategoricalEquivalence_of_iso_iter isoX
  exact IsBicategoricalEquivalence.comp hIsoY (IsBicategoricalEquivalence.comp (h₂ Q) hIsoX)

/-- **Exact equivalence between iterated base-change localization and `functorQCatPostcomp K`
localization**:
for any quasicategory `K`, `v : Δ[0] ⟶ Δ[1]` `[Mono v]`, and `ell : A ⟶ L` inverting `W`,
`IsWLocalizationEquivalence` for `arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)`
holds if and only if it holds for `functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)`. -/
theorem iteratedArrowBaseChangeFirstMap_isWLocalizationEquivalence_iff_postcomp
    (K : SSet.{u}) [SSet.Quasicategory K]
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom) :
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking (Δ[1] : SSet.{u})
        (A := (functorQCat K A (canonicalFunctorQuasicategory K A)).obj) (pointwiseEdgeMarking K W))
      (arrowVertexBaseChangeEdgeMarking
        (A := functorQCat K A (canonicalFunctorQuasicategory K A))
        (L := functorQCat K L (canonicalFunctorQuasicategory K L))
        v (pointwiseEdgeMarking K W) (functorQCatPostcomp K ell))
      (arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)).hom
      (pushoutBaseChangeFirstMap_preservesMarking
        (A := functorQCat K A (canonicalFunctorQuasicategory K A))
        (L := functorQCat K L (canonicalFunctorQuasicategory K L))
        (W := pointwiseEdgeMarking K W)
        (ell := functorQCatPostcomp K ell) (IsPushout.id_horiz v)
        (functorQCatPostcomp_invertsPointwiseMarkedEdges K hEll)) ↔
    IsWLocalizationEquivalence
      (pointwiseEdgeMarking K (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W))
      (pointwiseEdgeMarking K (arrowVertexBaseChangeEdgeMarking v W ell))
      (functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)).hom
      (fun e he k ↦ by
        have hcomp := ihom_map_comp_eval K (arrowVertexBaseChangeFirstMap v ell).hom k
        have happ := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) hcomp) e
        change (internalHomEvaluationAtVertex K _ k).app (op ⦋1⦌)
            (((ihom K).map (arrowVertexBaseChangeFirstMap v ell).hom).app (op ⦋1⦌) e) =
          (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌)
            ((internalHomEvaluationAtVertex K _ k).app (op ⦋1⦌) e) at happ
        change (arrowVertexBaseChangeEdgeMarking v W ell).marked
          ((internalHomEvaluationAtVertex K _ k).app (op ⦋1⦌)
            (((ihom K).map (arrowVertexBaseChangeFirstMap v ell).hom).app (op ⦋1⦌) e))
        rw [happ]
        exact pushoutBaseChangeFirstMap_preservesMarking (IsPushout.id_horiz v) hEll _ (he k)) := by
  let iso := iterArrowVertexBaseChangePostcompIso K v ell
  have hdom_hom : ∀ e,
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) (pointwiseEdgeMarking K W)).marked e →
      (pointwiseEdgeMarking K (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)).marked
        (iso.domIso.hom.app (op ⦋1⦌) e) :=
    fun e he ↦ (iterArrowVertexBaseChangePostcompIso_domIso_pointwiseMarking K v W ell e).1 he
  have hdom_inv : ∀ e,
      (pointwiseEdgeMarking K (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)).marked e →
      (pointwiseEdgeMarking (Δ[1] : SSet.{u}) (pointwiseEdgeMarking K W)).marked
        (iso.domIso.inv.app (op ⦋1⦌) e) := by
    intro e he
    refine (iterArrowVertexBaseChangePostcompIso_domIso_pointwiseMarking K v W ell
      (iso.domIso.inv.app (op ⦋1⦌) e)).2 ?_
    have hid := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) iso.domIso.inv_hom_id) e
    simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] using
      Eq.mp (congrArg _ hid.symm) he
  have hcod_hom : ∀ e,
      (arrowVertexBaseChangeEdgeMarking v (pointwiseEdgeMarking K W)
        (functorQCatPostcomp K ell)).marked e →
      (pointwiseEdgeMarking K (arrowVertexBaseChangeEdgeMarking v W ell)).marked
        (iso.codIso.hom.app (op ⦋1⦌) e) :=
    fun e he ↦ (iterArrowVertexBaseChangePostcompIso_codIso_baseChangeMarking K v W ell e).1 he
  have hcod_inv : ∀ e,
      (pointwiseEdgeMarking K (arrowVertexBaseChangeEdgeMarking v W ell)).marked e →
      (arrowVertexBaseChangeEdgeMarking v (pointwiseEdgeMarking K W)
        (functorQCatPostcomp K ell)).marked (iso.codIso.inv.app (op ⦋1⦌) e) := by
    intro e he
    refine (iterArrowVertexBaseChangePostcompIso_codIso_baseChangeMarking K v W ell
      (iso.codIso.inv.app (op ⦋1⦌) e)).2 ?_
    have hid := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) iso.codIso.inv_hom_id) e
    simpa only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply] using
      Eq.mp (congrArg _ hid.symm) he
  have hcomm_inv :
      (functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)).hom ≫ iso.codIso.inv =
        iso.domIso.inv ≫ (arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)).hom := by
    let dIso : (functorQCat (Δ[1] : SSet.{u}) (functorQCat K A (canonicalFunctorQuasicategory K A))
        (canonicalFunctorQuasicategory _ _)).obj ≅
      (functorQCat K (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory _ _))
        (canonicalFunctorQuasicategory _ _)).obj := iso.domIso
    let cIso : (arrowVertexBaseChangeQCat v (functorQCatPostcomp K ell)).obj ≅
      (functorQCat K (arrowVertexBaseChangeQCat v ell)
        (canonicalFunctorQuasicategory _ _)).obj := iso.codIso
    let f1 := (arrowVertexBaseChangeFirstMap v (functorQCatPostcomp K ell)).hom
    let f2 := (functorQCatPostcomp K (arrowVertexBaseChangeFirstMap v ell)).hom
    have hcm : f1 ≫ cIso.hom = dIso.hom ≫ f2 := iso.comm
    calc
      f2 ≫ cIso.inv = (dIso.inv ≫ dIso.hom) ≫ f2 ≫ cIso.inv := by
        rw [dIso.inv_hom_id, Category.id_comp]
      _ = dIso.inv ≫ (dIso.hom ≫ f2) ≫ cIso.inv := by simp only [Category.assoc]
      _ = dIso.inv ≫ (f1 ≫ cIso.hom) ≫ cIso.inv := by rw [← hcm]
      _ = dIso.inv ≫ f1 := by rw [Category.assoc, cIso.hom_inv_id, Category.comp_id]
  let dIso : (functorQCat (Δ[1] : SSet.{u}) (functorQCat K A (canonicalFunctorQuasicategory K A))
      (canonicalFunctorQuasicategory _ _)).obj ≅
    (functorQCat K (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory _ _))
      (canonicalFunctorQuasicategory _ _)).obj := iso.domIso
  let cIso : (arrowVertexBaseChangeQCat v (functorQCatPostcomp K ell)).obj ≅
    (functorQCat K (arrowVertexBaseChangeQCat v ell)
      (canonicalFunctorQuasicategory _ _)).obj := iso.codIso
  constructor
  · intro h1
    exact isWLocalizationEquivalence_of_marked_iso _ _ dIso.symm cIso.symm
      hcomm_inv hdom_inv hdom_hom hcod_inv hcod_hom h1
  · intro h2
    exact isWLocalizationEquivalence_of_marked_iso _ _ dIso cIso
      iso.comm hdom_hom hdom_inv hcod_hom hcod_inv h2

end PostcompIsoMarking

/-! ## Section 2: General Arrow Base-Change Marking Reflection from Edge Factorization -/

section ArrowBaseChangeReflection

/-- Left-roof 2-simplex factorization property for `arrowVertexBaseChangeFirstMap v ell`. -/
def IterArrowVertexBaseChangeLeftEdgeFactorization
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

/-- Right-roof 2-simplex factorization property for `arrowVertexBaseChangeFirstMap v ell`. -/
def IterArrowVertexBaseChangeRightEdgeFactorization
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

private lemma natTrans_delta_apply_iter {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    Y.δ i (f.app (op ⦋n + 1⦌) x) = f.app (op ⦋n⦌) (X.δ i x) :=
  (NatTrans.naturality_apply f (SimplexCategory.δ i).op x).symm

private lemma edgeIsEquivalence_d1_of_d2_d0_iter {Q : SSet.{u}} [SSet.Quasicategory Q]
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
    edgeIsEquivalence_of_edge_eq e0 (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) rfl h0
  have h1' : EdgeIsEquivalence e1 := by
    unfold EdgeIsEquivalence at h2 h0' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    rw [← hcomp_eq]
    exact inferInstance
  exact edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) e1 rfl h1'

private lemma edgeIsEquivalence_d0_of_d2_d1_iter {Q : SSet.{u}} [SSet.Quasicategory Q]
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
  have h1' : EdgeIsEquivalence e1 :=
    edgeIsEquivalence_of_edge_eq e1 (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) rfl h1
  have h0' : EdgeIsEquivalence e0 := by
    unfold EdgeIsEquivalence at h2 h1' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    exact IsIso.of_isIso_fac_left hcomp_eq
  exact edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) e0 rfl h0'

private lemma edgeIsEquivalence_d2_of_d0_d1_iter {Q : SSet.{u}} [SSet.Quasicategory Q]
    (σ : Q _⦋2⦌)
    (h0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)))
    (h1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ))) :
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
  have h1' : EdgeIsEquivalence e1 :=
    edgeIsEquivalence_of_edge_eq e1 (SSet.Edge.mk' (Q.δ (1 : Fin 3) σ)) rfl h1
  have h0' : EdgeIsEquivalence e0 :=
    edgeIsEquivalence_of_edge_eq e0 (SSet.Edge.mk' (Q.δ (0 : Fin 3) σ)) rfl h0
  have h2' : EdgeIsEquivalence e2 := by
    unfold EdgeIsEquivalence at h1' h0' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    exact IsIso.of_isIso_fac_right hcomp_eq
  exact edgeIsEquivalence_of_edge_eq (SSet.Edge.mk' (Q.δ (2 : Fin 3) σ)) e2 rfl h2'

/-- **General arrow base-change marking reflection from left-roof 2-simplex factorization**:
if `IterArrowVertexBaseChangeLeftEdgeFactorization v W ell` holds, then
`arrowVertexBaseChangeFirstMap v ell` unconditionally reflects
`arrowVertexBaseChangeEdgeMarking v W ell`. -/
theorem arrowVertexBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hFac : IterArrowVertexBaseChangeLeftEdgeFactorization v W ell)
    (Q : SSet.QCat.{u})
    (F : (arrowVertexBaseChangeQCat v ell).obj ⟶ Q.obj)
    (hF : InvertsMarkedEdges (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      ((arrowVertexBaseChangeFirstMap v ell).hom ≫ F)) :
    InvertsMarkedEdges (arrowVertexBaseChangeEdgeMarking v W ell) F := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory (arrowVertexBaseChangeQCat v ell).obj :=
    (arrowVertexBaseChangeQCat v ell).property
  intro e_B he_B
  obtain ⟨sqA, P_B, α_B, hsqA_marked, _, hPB_d2_equiv, hPB_d0, _, hα_d2, hα_d1, hα_d0_equiv⟩ :=
    hFac e_B he_B
  have hF_sqA : EdgeIsEquivalence (SSet.Edge.mk'
      (F.app (op ⦋1⦌) ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) sqA))) :=
    edgeIsEquivalence_of_edge_eq _
      ((SSet.Edge.mk' sqA).map ((arrowVertexBaseChangeFirstMap v ell).hom ≫ F)) rfl
      (hF sqA hsqA_marked)
  have hFP_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) P_B))) := by
    rw [natTrans_delta_apply_iter F (2 : Fin 3) P_B]
    exact edgeIsEquivalence_mk'_map_iter F hPB_d2_equiv
  have hFP_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) P_B))) := by
    rw [natTrans_delta_apply_iter F (0 : Fin 3) P_B, hPB_d0]
    exact hF_sqA
  have hFP_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) P_B))) :=
    edgeIsEquivalence_d1_of_d2_d0_iter (F.app (op ⦋2⦌) P_B) hFP_d2 hFP_d0
  have hFα_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) α_B))) := by
    rw [natTrans_delta_apply_iter F (1 : Fin 3) α_B, hα_d1,
      ← natTrans_delta_apply_iter F (1 : Fin 3) P_B]
    exact hFP_d1
  have hFα_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) α_B))) := by
    rw [natTrans_delta_apply_iter F (0 : Fin 3) α_B]
    exact edgeIsEquivalence_mk'_map_iter F hα_d0_equiv
  have hFα_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) α_B))) :=
    edgeIsEquivalence_d2_of_d0_d1_iter (F.app (op ⦋2⦌) α_B) hFα_d0 hFα_d1
  have heq : F.app (op ⦋1⦌) e_B = Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) α_B) := by
    rw [natTrans_delta_apply_iter F (2 : Fin 3) α_B, hα_d2]
  exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) α_B)))
    heq hFα_d2

/-- **General arrow base-change marking reflection from right-roof 2-simplex factorization**. -/
theorem arrowVertexBaseChangeFirstMap_reflectsMarking_of_rightEdgeFactorization
    (v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) [Mono v]
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hFac : IterArrowVertexBaseChangeRightEdgeFactorization v W ell)
    (Q : SSet.QCat.{u})
    (F : (arrowVertexBaseChangeQCat v ell).obj ⟶ Q.obj)
    (hF : InvertsMarkedEdges (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W)
      ((arrowVertexBaseChangeFirstMap v ell).hom ≫ F)) :
    InvertsMarkedEdges (arrowVertexBaseChangeEdgeMarking v W ell) F := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  have _ : SSet.Quasicategory (arrowVertexBaseChangeQCat v ell).obj :=
    (arrowVertexBaseChangeQCat v ell).property
  intro e_B he_B
  obtain ⟨sqA, P_B, α_B, hsqA_marked, _, hPB_d2, hPB_d0_equiv, _, hα_d2_equiv, hα_d1, hα_d0⟩ :=
    hFac e_B he_B
  have hF_sqA : EdgeIsEquivalence (SSet.Edge.mk'
      (F.app (op ⦋1⦌) ((arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋1⦌) sqA))) :=
    edgeIsEquivalence_of_edge_eq _
      ((SSet.Edge.mk' sqA).map ((arrowVertexBaseChangeFirstMap v ell).hom ≫ F)) rfl
      (hF sqA hsqA_marked)
  have hFP_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) P_B))) := by
    rw [natTrans_delta_apply_iter F (2 : Fin 3) P_B, hPB_d2]
    exact hF_sqA
  have hFP_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) P_B))) := by
    rw [natTrans_delta_apply_iter F (0 : Fin 3) P_B]
    exact edgeIsEquivalence_mk'_map_iter F hPB_d0_equiv
  have hFP_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) P_B))) :=
    edgeIsEquivalence_d1_of_d2_d0_iter (F.app (op ⦋2⦌) P_B) hFP_d2 hFP_d0
  have hFα_d2 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) (F.app (op ⦋2⦌) α_B))) := by
    rw [natTrans_delta_apply_iter F (2 : Fin 3) α_B]
    exact edgeIsEquivalence_mk'_map_iter F hα_d2_equiv
  have hFα_d1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) (F.app (op ⦋2⦌) α_B))) := by
    rw [natTrans_delta_apply_iter F (1 : Fin 3) α_B, hα_d1,
      ← natTrans_delta_apply_iter F (1 : Fin 3) P_B]
    exact hFP_d1
  have hFα_d0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) α_B))) :=
    edgeIsEquivalence_d0_of_d2_d1_iter (F.app (op ⦋2⦌) α_B) hFα_d2 hFα_d1
  have heq : F.app (op ⦋1⦌) e_B = Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) α_B) := by
    rw [natTrans_delta_apply_iter F (0 : Fin 3) α_B, hα_d0]
  exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) (F.app (op ⦋2⦌) α_B)))
    heq hFα_d0

/-- Direct-DG specialization discharging `hIterReflect` from iterated left-roof 2-simplex
factorization on `Fun(Δ[1], directDGHomotopyCoherentNerveQCat)`. -/
theorem directDG_iteratedSourceBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization
    (hIterLeftFac : IterArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGArrowQCatEdgeMarking
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (Q : SSet.QCat.{1})
    (F : (arrowVertexBaseChangeQCat
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).obj ⟶ Q.obj)
    (hF : InvertsMarkedEdges
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGArrowQCatEdgeMarking)
      ((arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)).hom ≫ F)) :
    InvertsMarkedEdges
      (arrowVertexBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) F :=
  arrowVertexBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
    hIterLeftFac Q F hF

end ArrowBaseChangeReflection

/-! ## Section 3: Unconditional `pStarProdProj` Fibrations & Fiberwise Transfer for Source Base Change -/

section SourceBaseChangePStarProd

private lemma stdSimplexDelta1_eq_standardIntervalZero :
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) =
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫
        EnrichedMappingCylinder.standardIntervalZero := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext; intro i
  fin_cases i
  rfl

/-- Strict isomorphism `(ihom (Δ[0] : SSet.{u})).obj A.obj ≅ A.obj` identifying
`internalHomPrecomp (δ 1) A.obj` with `(qcatArrowDom A).hom`. -/
private noncomputable def iterIhomDeltaZeroIso (A : SSet.QCat.{u}) :
    ((ihom (Δ[0] : SSet.{u})).obj A.obj) ≅ A.obj :=
  let e0 : (Δ[0] : SSet.{u}) ≅ (𝟙_ SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let uHom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj := (functorQCatUnitIso A).hom.hom
  let uInv : A.obj ⟶ ((ihom (𝟙_ SSet.{u})).obj A.obj) := (functorQCatUnitIso A).inv.hom
  { hom := (MonoidalClosed.pre e0.inv).app A.obj ≫ uHom
    inv := uInv ≫ (MonoidalClosed.pre e0.hom).app A.obj
    hom_inv_id := by
      rw [Category.assoc, ← Category.assoc uHom,
        show uHom ≫ uInv = 𝟙 _ from
          congrArg (fun m ↦ m.hom) (functorQCatUnitIso A).hom_inv_id,
        Category.id_comp]
      simpa [internalHomPrecomp] using
        (internalHomPrecomp_comp e0.hom e0.inv A.obj).trans
          (by rw [e0.hom_inv_id]; exact internalHomPrecomp_id_iter _ _)
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc ((MonoidalClosed.pre e0.hom).app A.obj),
        show (MonoidalClosed.pre e0.hom).app A.obj ≫ (MonoidalClosed.pre e0.inv).app A.obj = 𝟙 _ from
          (internalHomPrecomp_comp e0.inv e0.hom A.obj).trans
            (by rw [e0.inv_hom_id]; exact internalHomPrecomp_id_iter _ _),
        Category.id_comp]
      exact congrArg (fun m ↦ m.hom) (functorQCatUnitIso A).inv_hom_id }

private lemma internalHomPrecomp_delta1_comp_ihomDeltaZeroIso (A : SSet.QCat.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
        A.obj ≫ (iterIhomDeltaZeroIso A).hom = (qcatArrowDom A).hom := by
  let e0 : (Δ[0] : SSet.{u}) ≅ (𝟙_ SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let uHom : ((ihom (𝟙_ SSet.{u})).obj A.obj) ⟶ A.obj := (functorQCatUnitIso A).hom.hom
  change internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
      A.obj ≫ ((MonoidalClosed.pre e0.inv).app A.obj ≫ uHom) =
    internalHomPrecomp EnrichedMappingCylinder.standardIntervalZero A.obj ≫ uHom
  rw [← Category.assoc]
  have hcomp : internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj ≫
      (MonoidalClosed.pre e0.inv).app A.obj =
      internalHomPrecomp
        (e0.inv ≫
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))) A.obj :=
    internalHomPrecomp_comp _ _ A.obj
  rw [hcomp]
  have heq :
      e0.inv ≫
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) =
        EnrichedMappingCylinder.standardIntervalZero := by
    rw [stdSimplexDelta1_eq_standardIntervalZero, Iso.inv_hom_id_assoc]
  rw [heq]

/-- **Unconditional simplex inner-horn pullback stability for `internalHomPrecomp (δ 1) A.obj`**:
holds for ANY quasicategory `A : SSet.QCat.{u}` (including `Fun(Δ[1], directDGHomotopyCoherentNerveQCat)`). -/
theorem arrowDom_internalHomPrecomp_simplex_horn_bicategoricalEquivalence
    (A : SSet.QCat.{u}) (Q : SSet.QCat.{u})
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ ((ihom (Δ[0] : SSet.{u})).obj A.obj)) :
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn (n + 2) k).ι
            (pullback.fst g (internalHomPrecomp
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)))
          Q.obj) :
        internalHomQCat
          (pullback g (internalHomPrecomp
            (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj))
          Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn (n + 2) k).ι
              (pullback.fst g (internalHomPrecomp
                (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)))
            Q.obj inferInstance) := by
  have _ : SSet.Quasicategory Q.obj := Q.property
  let p : (qcatArrow A).obj ⟶ ((ihom (Δ[0] : SSet.{u})).obj A.obj) := internalHomPrecomp
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
  let e0 := iterIhomDeltaZeroIso A
  let σ : (Δ[n + 2] : SSet.{u}) ⟶ A.obj := g ≫ e0.hom
  have hp_eq : p ≫ e0.hom = (qcatArrowDom A).hom :=
    internalHomPrecomp_delta1_comp_ihomDeltaZeroIso A
  have hbase := qcatArrowDom_pullback_horn_internalHomPrecomp_isBicategoricalEquivalence
    A n k hk0 hkn σ Q
  let isoTop : pullback g p ≅ pullback σ (qcatArrowDom A).hom :=
    { hom := pullback.lift (pullback.fst g p) (pullback.snd g p) (by
        dsimp only [σ]
        rw [← Category.assoc, pullback.condition, Category.assoc, hp_eq])
      inv := pullback.lift (pullback.fst σ (qcatArrowDom A).hom)
        (pullback.snd σ (qcatArrowDom A).hom) (by
        have hc : (pullback.fst σ (qcatArrowDom A).hom ≫ g) ≫ e0.hom =
            (pullback.snd σ (qcatArrowDom A).hom ≫ p) ≫ e0.hom := by
          rw [Category.assoc, Category.assoc, hp_eq]
          exact pullback.condition (f := σ) (g := (qcatArrowDom A).hom)
        exact (cancel_mono e0.hom).1 hc)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let isoBot : pullback (SSet.horn (n + 2) k).ι (pullback.fst g p) ≅
      pullback ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom :=
    { hom := pullback.lift (pullback.fst _ (pullback.fst g p))
        (pullback.snd _ (pullback.fst g p) ≫ pullback.snd g p) (by
        dsimp only [σ]
        calc
          pullback.fst _ (pullback.fst g p) ≫ (SSet.horn (n + 2) k).ι ≫ g ≫ e0.hom
              = (pullback.fst _ (pullback.fst g p) ≫ (SSet.horn (n + 2) k).ι) ≫ g ≫ e0.hom := by
                simp only [Category.assoc]
          _ = (pullback.snd _ (pullback.fst g p) ≫ pullback.fst g p) ≫ g ≫ e0.hom := by
                rw [pullback.condition]
          _ = pullback.snd _ (pullback.fst g p) ≫ (pullback.fst g p ≫ g) ≫ e0.hom := by
                simp only [Category.assoc]
          _ = pullback.snd _ (pullback.fst g p) ≫ (pullback.snd g p ≫ p) ≫ e0.hom := by
                rw [pullback.condition]
          _ = (pullback.snd _ (pullback.fst g p) ≫ pullback.snd g p) ≫ (qcatArrowDom A).hom := by
                simp only [Category.assoc, hp_eq])
      inv := pullback.lift (pullback.fst ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom)
        (pullback.lift (pullback.fst ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom ≫ (SSet.horn (n + 2) k).ι)
          (pullback.snd ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom) (by
            have hc : ((pullback.fst ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom ≫
                (SSet.horn (n + 2) k).ι) ≫ g) ≫ e0.hom =
                (pullback.snd ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom ≫ p) ≫ e0.hom := by
              rw [Category.assoc (pullback.snd _ _), hp_eq,
                ← pullback.condition (f := (SSet.horn (n + 2) k).ι ≫ σ)
                  (g := (qcatArrowDom A).hom)]
              dsimp only [σ]
              simp only [Category.assoc]
            exact (cancel_mono e0.hom).1 hc))
        (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext
          · simp [pullback.condition]
          · simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hcomm :
      pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p) ≫ isoTop.hom =
        isoBot.hom ≫
          pullback.map ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom
            σ (qcatArrowDom A).hom (SSet.horn (n + 2) k).ι (𝟙 (qcatArrow A).obj) (𝟙 A.obj)
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id]) := by
    apply pullback.hom_ext <;> simp [isoTop, isoBot, pullback.condition]
  let eTopQ : internalHomQCat (pullback σ (qcatArrowDom A).hom) Q.obj inferInstance ≅
      internalHomQCat (pullback g p) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoTop.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoTop.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.inv isoTop.hom Q.obj).trans
          (by rw [isoTop.inv_hom_id]; exact internalHomPrecomp_id_iter _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.hom isoTop.inv Q.obj).trans
          (by rw [isoTop.hom_inv_id]; exact internalHomPrecomp_id_iter _ _) }
  let eBotQ : internalHomQCat (pullback ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom)
        Q.obj inferInstance ≅
      internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p))
        Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoBot.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoBot.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.inv isoBot.hom Q.obj).trans
          (by rw [isoBot.inv_hom_id]; exact internalHomPrecomp_id_iter _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.hom isoBot.inv Q.obj).trans
          (by rw [isoBot.hom_inv_id]; exact internalHomPrecomp_id_iter _ _) }
  have hmap :
      (ObjectProperty.homMk
        (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj) :
        internalHomQCat (pullback g p) Q.obj inferInstance ⟶
          internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p))
            Q.obj inferInstance) =
      eTopQ.inv ≫
        functorQCatRestriction
          (pullback.map ((SSet.horn (n + 2) k).ι ≫ σ) (qcatArrowDom A).hom
            σ (qcatArrowDom A).hom (SSet.horn (n + 2) k).ι (𝟙 (qcatArrow A).obj) (𝟙 A.obj)
            (by rw [Category.comp_id]) (by rw [Category.id_comp, Category.comp_id])) Q ≫
        eBotQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp _ Q.obj =
      internalHomPrecomp isoTop.inv Q.obj ≫ internalHomPrecomp _ Q.obj ≫
        internalHomPrecomp isoBot.hom Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp]
    congr 1
    rw [← hcomm, Category.assoc, isoTop.hom_inv_id, Category.comp_id]
  change IsBicategoricalEquivalence
    (ObjectProperty.homMk
      (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj) :
      internalHomQCat (pullback g p) Q.obj inferInstance ⟶
        internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g p)) Q.obj inferInstance)
  rw [hmap]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_iter eTopQ.symm)
    (IsBicategoricalEquivalence.comp hbase (isBicategoricalEquivalence_of_iso_iter eBotQ))

/-- **Unconditional `InnerFibration`** for `pStarProdProj (internalHomPrecomp (δ 1) A.obj) Q.obj`
for ANY quasicategory `A` and `Q`. -/
theorem pStarProdProj_arrowDom_innerFibration (A Q : SSet.QCat.{u}) :
    SSet.InnerFibration
      (pStarProdProj
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj) :=
  pStarProdProj_innerFibration_of_simplex_horn_pullback _ Q
    (arrowDom_internalHomPrecomp_simplex_horn_bicategoricalEquivalence A Q)

/-- **Unconditional `QCatIsofibration`** for `pStarProdProj (internalHomPrecomp (δ 1) A.obj) Q.obj`
for ANY quasicategory `A` and `Q`. -/
theorem pStarProdProj_arrowDom_qcatIsofibration (A Q : SSet.QCat.{u}) :
    QCatIsofibration
      (pStarProdProj
        (internalHomPrecomp
          (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
        Q.obj) := by
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory (functorQCat (Δ[1] : SSet.{u}) A
      (canonicalFunctorQuasicategory _ _)).obj :=
    (functorQCat (Δ[1] : SSet.{u}) A (canonicalFunctorQuasicategory _ _)).property
  have _ : SSet.Quasicategory (functorQCat (Δ[0] : SSet.{u}) A
      (canonicalFunctorQuasicategory _ _)).obj :=
    (functorQCat (Δ[0] : SSet.{u}) A (canonicalFunctorQuasicategory _ _)).property
  exact pStarProdProj_qcatIsofibration_of_innerFibration _
    (qcatIsofibration_functorQCatRestriction
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A)
    Q (pStarProdProj_arrowDom_innerFibration A Q)

/-- **Unconditional simplex inner-horn pullback stability for the pulled-back source base-change
projection `pullback.fst r0 pL : arrowVertexBaseChangeQCat (δ 1) ell ⟶ Fun(Δ[0], A)`**. -/
theorem sourceBaseChange_proj_simplex_horn_bicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u})
    (n : ℕ) (k : Fin (n + 3)) (hk0 : 0 < k) (hkn : k < Fin.last (n + 2))
    (g : (Δ[n + 2] : SSet.{u}) ⟶ ((ihom (Δ[0] : SSet.{u})).obj A.obj)) :
    let r0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL : ((ihom (Δ[1] : SSet.{u})).obj L.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
    have : SSet.Quasicategory Q.obj := Q.property
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL))) Q.obj) :
        internalHomQCat (pullback g (pullback.fst r0 pL)) Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)))
            Q.obj inferInstance) := by
  intro r0 pL
  have _ : SSet.Quasicategory Q.obj := Q.property
  let gL : (Δ[n + 2] : SSet.{u}) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) := g ≫ r0
  have hbase := arrowDom_internalHomPrecomp_simplex_horn_bicategoricalEquivalence L Q n k hk0 hkn gL
  let isoTop : pullback g (pullback.fst r0 pL) ≅ pullback gL pL :=
    { hom := pullback.lift (pullback.fst g (pullback.fst r0 pL))
        (pullback.snd g (pullback.fst r0 pL) ≫ pullback.snd r0 pL) (by
        dsimp only [gL]
        rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition, ← Category.assoc])
      inv := pullback.lift (pullback.fst gL pL)
        (pullback.lift (pullback.fst gL pL ≫ g) (pullback.snd gL pL)
          (by rw [Category.assoc]; exact pullback.condition))
        (by simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · apply pullback.hom_ext <;> simp [pullback.condition]
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let isoBot : pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)) ≅
      pullback (SSet.horn (n + 2) k).ι (pullback.fst gL pL) :=
    { hom := pullback.lift (pullback.fst _ (pullback.fst g (pullback.fst r0 pL)))
        (pullback.snd _ (pullback.fst g (pullback.fst r0 pL)) ≫ isoTop.hom) (by
        rw [Category.assoc, show isoTop.hom ≫ pullback.fst gL pL =
          pullback.fst g (pullback.fst r0 pL) from pullback.lift_fst _ _ _]
        exact pullback.condition)
      inv := pullback.lift (pullback.fst _ (pullback.fst gL pL))
        (pullback.snd _ (pullback.fst gL pL) ≫ isoTop.inv) (by
        rw [Category.assoc, show isoTop.inv ≫ pullback.fst g (pullback.fst r0 pL) =
          pullback.fst gL pL from pullback.lift_fst _ _ _]
        exact pullback.condition)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc, isoTop.hom_inv_id]
      inv_hom_id := by
        apply pullback.hom_ext
        · simp
        · simp [Category.assoc, isoTop.inv_hom_id] }
  have hcomm :
      pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)) ≫ isoTop.hom =
        isoBot.hom ≫ pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst gL pL) := by
    simp [isoBot]
  let eTopQ : internalHomQCat (pullback gL pL) Q.obj inferInstance ≅
      internalHomQCat (pullback g (pullback.fst r0 pL)) Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoTop.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoTop.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.inv isoTop.hom Q.obj).trans
          (by rw [isoTop.inv_hom_id]; exact internalHomPrecomp_id_iter _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoTop.hom isoTop.inv Q.obj).trans
          (by rw [isoTop.hom_inv_id]; exact internalHomPrecomp_id_iter _ _) }
  let eBotQ : internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst gL pL))
        Q.obj inferInstance ≅
      internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)))
        Q.obj inferInstance :=
    { hom := ObjectProperty.homMk (internalHomPrecomp isoBot.hom Q.obj)
      inv := ObjectProperty.homMk (internalHomPrecomp isoBot.inv Q.obj)
      hom_inv_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.inv isoBot.hom Q.obj).trans
          (by rw [isoBot.inv_hom_id]; exact internalHomPrecomp_id_iter _ _)
      inv_hom_id := by
        apply ObjectProperty.hom_ext SSet.Quasicategory
        exact (internalHomPrecomp_comp isoBot.hom isoBot.inv Q.obj).trans
          (by rw [isoBot.hom_inv_id]; exact internalHomPrecomp_id_iter _ _) }
  have hmap :
      (ObjectProperty.homMk
        (internalHomPrecomp
          (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL))) Q.obj) :
        internalHomQCat (pullback g (pullback.fst r0 pL)) Q.obj inferInstance ⟶
          internalHomQCat
            (pullback (SSet.horn (n + 2) k).ι (pullback.fst g (pullback.fst r0 pL)))
            Q.obj inferInstance) =
      eTopQ.inv ≫
        (ObjectProperty.homMk
          (internalHomPrecomp (pullback.snd (SSet.horn (n + 2) k).ι (pullback.fst gL pL)) Q.obj) :
          internalHomQCat (pullback gL pL) Q.obj inferInstance ⟶
            internalHomQCat (pullback (SSet.horn (n + 2) k).ι (pullback.fst gL pL))
              Q.obj inferInstance) ≫
        eBotQ.hom := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    change internalHomPrecomp _ Q.obj =
      internalHomPrecomp isoTop.inv Q.obj ≫ internalHomPrecomp _ Q.obj ≫
        internalHomPrecomp isoBot.hom Q.obj
    rw [internalHomPrecomp_comp, internalHomPrecomp_comp, ← hcomm,
      Category.assoc, isoTop.hom_inv_id, Category.comp_id]
  dsimp only
  rw [hmap]
  exact IsBicategoricalEquivalence.comp (isBicategoricalEquivalence_of_iso_iter eTopQ.symm)
    (IsBicategoricalEquivalence.comp hbase (isBicategoricalEquivalence_of_iso_iter eBotQ))

/-- **Unconditional `InnerFibration`** for `pStarProdProj` of the source base-change projection
`pullback.fst r0 pL : arrowVertexBaseChangeQCat (δ 1) ell ⟶ Fun(Δ[0], A)`. -/
theorem pStarProdProj_sourceBaseChange_innerFibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u}) :
    let r0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL : ((ihom (Δ[1] : SSet.{u})).obj L.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
    SSet.InnerFibration (pStarProdProj (pullback.fst r0 pL) Q.obj) :=
  pStarProdProj_innerFibration_of_simplex_horn_pullback _ Q
    (sourceBaseChange_proj_simplex_horn_bicategoricalEquivalence ell Q)

/-- **Unconditional `QCatIsofibration`** for `pStarProdProj` of the source base-change projection
`pullback.fst r0 pL : arrowVertexBaseChangeQCat (δ 1) ell ⟶ Fun(Δ[0], A)`. -/
theorem pStarProdProj_sourceBaseChange_qcatIsofibration
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (Q : SSet.QCat.{u}) :
    let r0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
    let pL : ((ihom (Δ[1] : SSet.{u})).obj L.obj) ⟶ ((ihom (Δ[0] : SSet.{u})).obj L.obj) :=
      internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj
    QCatIsofibration (pStarProdProj (pullback.fst r0 pL) Q.obj) := by
  intro r0 pL
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj L.obj) := quasicategory_ihom
  have _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj L.obj) := quasicategory_ihom
  have hpL : QCatIsofibration pL :=
    qcatIsofibration_functorQCatRestriction
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L
  have hp2 : QCatIsofibration (pullback.fst r0 pL) := qcatIsofibration_pullback_fst r0 pL hpL
  have _ : SSet.InnerFibration (pullback.fst r0 pL) := hp2.innerFibration
  have _ : SSet.Quasicategory (pullback r0 pL) :=
    SSet.quasicategory_of_innerFibration (pullback.fst r0 pL)
  exact pStarProdProj_qcatIsofibration_of_innerFibration (pullback.fst r0 pL) hp2 Q
    (pStarProdProj_sourceBaseChange_innerFibration ell Q)

/-- **Fiberwise-to-total strict vertical localization for `arrowVertexBaseChangeFirstMap (δ 1) ell`**:
for ANY quasicategories `A, L`, marking `W` on `A`, and `ell : A ⟶ L` inverting `W`,
discharges `MappingQuasicategoryLocalizationProperty (strictVerticalFiberEdgeMarking (δ 1) W) (arrowVertexBaseChangeFirstMap (δ 1) ell)`
from fiberwise under-slice localization, Cartesian-lift preservation, and sections isofibration
hypotheses via `pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_cartesian`
and `vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence`. -/
theorem arrowVertexBaseChangeFirstMap_strictVerticalLocalization_of_fiberwise_cartesian
    {A L : SSet.QCat.{u}} {W : EdgeMarking A.obj} {ell : A ⟶ L}
    (hEll : InvertsMarkedEdges W ell.hom)
    (hcart : ∀ (Q : SSet.QCat.{u})
      (e : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌)
      (y : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
        Q.obj) _⦋0⦌),
      (pStarProdProj _ Q.obj).app (op ⦋0⦌) y =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ 0 e →
      ∃ u : (pStarProd
        (pullback.fst
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj))
        Q.obj) _⦋1⦌,
        (pStarProdProj _ Q.obj).app (op ⦋1⦌) u = e ∧
        (pStarProd _ Q.obj).δ 0 u = y ∧
        IsCartesianEdge (pStarProdProj _ Q.obj) u ∧
        IsCartesianEdge
          (pStarProdProj
            (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj)
            Q.obj)
          ((pStarProdPrecomp
            (arrowVertexBaseChangeFirstMap
              (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ell).hom
            (pullback.lift_fst _ _ _) Q.obj).app (op ⦋1⦌) u))
    (hfib : ∀ (Q : SSet.QCat.{u})
      (b : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌),
      have : SSet.Quasicategory Q.obj := Q.property
      let p₁ := internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
      let p₂ := pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
      let φ : ((ihom (Δ[1] : SSet.{u})).obj A.obj) ⟶
        pullback
          ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
          (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj) :=
        (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ell).hom
      let hφ : φ ≫ p₂ = p₁ := pullback.lift_fst _ _ _
      let W₁ := pointwiseEdgeMarking (Δ[1] : SSet.{u}) W
      let Wb := pullbackEdgeMarkingAlong (pullback.snd (endpointVertex _ b) p₁) W₁
      let φb := pullback.lift (pullback.fst (endpointVertex _ b) p₁)
        (pullback.snd (endpointVertex _ b) p₁ ≫ φ)
        (by rw [Category.assoc, hφ, pullback.condition])
      ∀ (hWb : InvertsMarkedEdges Wb φb),
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (internalHomPrecompToRelative Wb φb Q.obj hWb) :
          internalHomQCat (pullback (endpointVertex _ b) p₂) Q.obj inferInstance ⟶
            relativeInternalHomQCat Wb Q.obj
              (relativeInternalHom_quasicategory_of_quasicategory Wb)))
    (hSecIso : ∀ (Q : SSet.QCat.{u}),
      let B := (ihom (Δ[0] : SSet.{u})).obj A.obj
      let p₁ := internalHomPrecomp
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) A.obj
      let p₂ := pullback.fst
        ((ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj)
        (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) L.obj)
      have : SSet.Quasicategory Q.obj := Q.property
      QCatIsofibration ((ihom B).map (pStarProdProj p₂ Q.obj)) ∧
      QCatIsofibration ((ihom B).map
        (vfMarkedPStarProdProj (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W) p₁ Q.obj))) :
    MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) W)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) ell) := by
  let v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  have _ : SSet.Quasicategory A.obj := A.property
  have _ : SSet.Quasicategory L.obj := L.property
  let B : SSet.QCat.{u} := ⟨(ihom (Δ[0] : SSet.{u})).obj A.obj, quasicategory_ihom⟩
  have _ : SSet.Quasicategory B.obj := B.property
  let p₁ := internalHomPrecomp v A.obj
  let r0 := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp v L.obj
  let p₂ : pullback r0 pL ⟶ (ihom (Δ[0] : SSet.{u})).obj A.obj := pullback.fst r0 pL
  let φ := arrowVertexBaseChangeFirstMap v ell
  let φh : ((ihom (Δ[1] : SSet.{u})).obj A.obj) ⟶ pullback r0 pL := φ.hom
  have hφ : φ.hom ≫ p₂ = p₁ := pullback.lift_fst _ _ _
  have hφh : φh ≫ p₂ = p₁ := hφ
  let W₁ := pointwiseEdgeMarking (Δ[1] : SSet.{u}) W
  have hInvStrict : InvertsMarkedEdges (strictVerticalFiberEdgeMarking v W) φ.hom :=
    arrowVertexBaseChangeFirstMap_inverts_strictVerticalFiberEdgeMarking W v ell hEll
  have hMarkEq : vfStrictVerticalEdgeMarking p₁ W₁ = strictVerticalFiberEdgeMarking v W := rfl
  rw [← hMarkEq]
  have hInvVF : InvertsMarkedEdges (vfStrictVerticalEdgeMarking p₁ W₁) φ.hom := by
    rw [hMarkEq]; exact hInvStrict
  refine vfMappingLocalization_of_pStarProdMarked_bicategoricalEquivalence φ hφ W₁ hInvVF
    (fun Q ↦ ?_) (fun Q ↦ ?_)
  · have hIn1 : SSet.InnerFibration (pStarProdProj p₁ Q.obj) :=
      pStarProdProj_arrowDom_innerFibration A Q
    have hIn2 : SSet.InnerFibration (pStarProdProj p₂ Q.obj) :=
      pStarProdProj_sourceBaseChange_innerFibration ell Q
    exact ⟨hIn2, vfMarkedPStarProdProj_innerFibration W₁ p₁ Q.obj hIn1⟩
  · have _ : SSet.Quasicategory Q.obj := Q.property
    have : SSet.InnerFibration (pStarProdProj p₁ Q.obj) :=
      pStarProdProj_arrowDom_innerFibration A Q
    have : SSet.InnerFibration (pStarProdProj p₂ Q.obj) :=
      pStarProdProj_sourceBaseChange_innerFibration ell Q
    have hW : ∀ b : B.obj _⦋0⦌,
        InvertsMarkedEdges
          (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex B.obj b) p₁) W₁)
          (pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
            (pullback.snd (endpointVertex B.obj b) p₁ ≫ φh)
            (by rw [Category.assoc, hφh, pullback.condition])) := by
      intro b e he
      let e₁ := (pullback.snd (endpointVertex B.obj b) p₁).app (op ⦋1⦌) e
      have he₁_strict : (strictVerticalFiberEdgeMarking v W).marked e₁ := by
        refine ⟨⟨b, ?_⟩, he⟩
        have hcond := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌))
          (pullback.condition (f := endpointVertex B.obj b) (g := p₁))) e
        change (endpointVertex B.obj b).app (op ⦋1⦌)
            ((pullback.fst (endpointVertex B.obj b) p₁).app (op ⦋1⦌) e) =
          p₁.app (op ⦋1⦌) e₁ at hcond
        rw [← hcond]
        simp only [endpointVertex, SSet.const_app, SSet.Edge.id]
        exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ ConcreteCategory.hom (B.obj.map f.op) b)
          (SimplexCategory.Hom.ext _ _
            (OrderHom.ext _ _ (funext fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
      have hinv := hInvStrict e₁ he₁_strict
      let liftB := pullback.lift (pullback.fst (endpointVertex B.obj b) p₁)
        (pullback.snd (endpointVertex B.obj b) p₁ ≫ φh)
        (by rw [Category.assoc, hφh, pullback.condition])
      have hpb_eq :
          (pullback.snd (endpointVertex B.obj b) p₂).app (op ⦋1⦌)
            (liftB.app (op ⦋1⦌) e) =
          φh.app (op ⦋1⦌) e₁ :=
        have hlift : liftB ≫ pullback.snd (endpointVertex B.obj b) p₂ =
            pullback.snd (endpointVertex B.obj b) p₁ ≫ φh := pullback.lift_snd _ _ _
        congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) hlift) e
      have _ : SSet.Quasicategory (arrowVertexBaseChangeQCat v ell).obj :=
        (arrowVertexBaseChangeQCat v ell).property
      have _ : SSet.Quasicategory (pullback r0 pL) :=
        (arrowVertexBaseChangeQCat v ell).property
      have _ : SSet.InnerFibration p₂ :=
        (qcatIsofibration_pullback_fst _ _ (qcatIsofibration_functorQCatRestriction v L)).innerFibration
      have _ : SSet.InnerFibration pL :=
        (qcatIsofibration_functorQCatRestriction v L).innerFibration
      have _ : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b) p₂) :=
        innerFibration_of_isPullback (IsPullback.of_hasPullback (endpointVertex B.obj b) p₂)
      have _ : SSet.Quasicategory (pullback (endpointVertex B.obj b) p₂) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b) p₂)
      have _ : SSet.InnerFibration (pullback.fst (endpointVertex B.obj b ≫ r0) pL) :=
        innerFibration_of_isPullback
          (IsPullback.of_hasPullback (endpointVertex B.obj b ≫ r0) pL)
      have _ : SSet.Quasicategory (pullback (endpointVertex B.obj b ≫ r0) pL) :=
        SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex B.obj b ≫ r0) pL)
      let isoPb : pullback (endpointVertex B.obj b) p₂ ≅
          pullback (endpointVertex B.obj b ≫ r0) pL :=
        { hom := pullback.lift (pullback.fst (endpointVertex B.obj b) p₂)
            (pullback.snd (endpointVertex B.obj b) p₂ ≫ pullback.snd r0 pL) (by
              rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
                ← Category.assoc])
          inv := pullback.lift (pullback.fst (endpointVertex B.obj b ≫ r0) pL)
            (pullback.lift (pullback.fst (endpointVertex B.obj b ≫ r0) pL ≫ endpointVertex B.obj b)
              (pullback.snd (endpointVertex B.obj b ≫ r0) pL)
              (by rw [Category.assoc]; exact pullback.condition))
            (by dsimp only [p₂]; simp)
          hom_inv_id := by
            apply pullback.hom_ext
            · simp
            · apply pullback.hom_ext
              · simp [pullback.condition]; rfl
              · simp
          inv_hom_id := by apply pullback.hom_ext <;> simp }
      have hfst_eqv : EdgeIsEquivalence (SSet.Edge.mk'
          ((pullback.fst (endpointVertex B.obj b ≫ r0) pL).app (op ⦋1⦌)
            (isoPb.hom.app (op ⦋1⦌) (liftB.app (op ⦋1⦌) e)))) := by
        let d0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
        refine edgeIsEquivalence_of_edge_eq _ (SSet.Edge.id d0) ?_ (edgeIsEquivalence_id d0)
        apply SSet.stdSimplex.ext; intro i
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      have hsnd_eqv : EdgeIsEquivalence (SSet.Edge.mk'
          ((pullback.snd (endpointVertex B.obj b ≫ r0) pL).app (op ⦋1⦌)
            (isoPb.hom.app (op ⦋1⦌) (liftB.app (op ⦋1⦌) e)))) := by
        have h1 : (pullback.snd (endpointVertex B.obj b ≫ r0) pL).app (op ⦋1⦌)
            (isoPb.hom.app (op ⦋1⦌) (liftB.app (op ⦋1⦌) e)) =
            (pullback.snd r0 pL).app (op ⦋1⦌) (φh.app (op ⦋1⦌) e₁) := by
          have hls := congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌))
            (pullback.lift_snd (pullback.fst (endpointVertex B.obj b) p₂)
              (pullback.snd (endpointVertex B.obj b) p₂ ≫ pullback.snd r0 pL)
              (by rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition,
                ← Category.assoc]))) (liftB.app (op ⦋1⦌) e)
          change (pullback.snd (endpointVertex B.obj b ≫ r0) pL).app (op ⦋1⦌)
            (isoPb.hom.app (op ⦋1⦌) (liftB.app (op ⦋1⦌) e)) =
            (pullback.snd r0 pL).app (op ⦋1⦌)
              ((pullback.snd (endpointVertex B.obj b) p₂).app (op ⦋1⦌) (liftB.app (op ⦋1⦌) e)) at hls
          rw [hls, hpb_eq]
        exact edgeIsEquivalence_mk'_of_eq_iter h1
          (edgeIsEquivalence_mk'_map_iter (pullback.snd r0 pL)
            (edgeIsEquivalence_of_edge_eq _ ((SSet.Edge.mk' e₁).map φ.hom) rfl hinv))
      have hPbEqv : EdgeIsEquivalence (SSet.Edge.mk'
          (isoPb.hom.app (op ⦋1⦌) (liftB.app (op ⦋1⦌) e))) :=
        edgeIsEquivalence_pullback_functorRestriction
          (X := ⟨(Δ[0] : SSet.{u}), inferInstance⟩) (L := L) v
          (endpointVertex B.obj b ≫ r0) _ hfst_eqv hsnd_eqv
      have hback : liftB.app (op ⦋1⦌) e =
          isoPb.inv.app (op ⦋1⦌) (isoPb.hom.app (op ⦋1⦌) (liftB.app (op ⦋1⦌) e)) :=
        (congrFun (congrArg (fun m ↦ m.app (op ⦋1⦌)) isoPb.hom_inv_id) (liftB.app (op ⦋1⦌) e)).symm
      exact edgeIsEquivalence_of_edge_eq _ (SSet.Edge.mk' (liftB.app (op ⦋1⦌) e)) rfl
        (edgeIsEquivalence_mk'_of_eq_iter hback (edgeIsEquivalence_mk'_map_iter isoPb.inv hPbEqv))
    have hEqPM :=
      pStarProdPrecompToMarked_isBicategoricalEquivalence_of_fiberwise_cartesian
        (B := B) W₁ φh hφh Q hW (hcart Q) (fun b ↦ hfib Q b (hW b))
    have hSubEq : pStarProdMarked W₁ p₁ Q.obj = vfMarkedPStarProd W₁ p₁ Q.obj :=
      le_antisymm (fun U x hx ↦ hx) (fun U x hx ↦ hx)
    have heSubι : (eqToIso (congrArg
        (fun S : SSet.Subcomplex (pStarProd p₁ Q.obj) ↦ (S : SSet.{u})) hSubEq)).hom ≫
        (vfMarkedPStarProd W₁ p₁ Q.obj).ι = (pStarProdMarked W₁ p₁ Q.obj).ι := by
      cases hSubEq; exact Category.id_comp _
    let eSub : (pStarProdMarked W₁ p₁ Q.obj : SSet.{u}) ≅
        (vfMarkedPStarProd W₁ p₁ Q.obj : SSet.{u}) :=
      eqToIso (congrArg (fun S : SSet.Subcomplex (pStarProd p₁ Q.obj) ↦ (S : SSet.{u})) hSubEq)
    let ψ : pStarProd p₂ Q.obj ⟶ (vfMarkedPStarProd W₁ p₁ Q.obj : SSet.{u}) :=
      pStarProdPrecompToMarked W₁ φh hφh Q.obj hW ≫ eSub.hom
    have hψι : ψ ≫ (vfMarkedPStarProd W₁ p₁ Q.obj).ι = vfPStarProdPrecomp φ.hom hφ Q.obj := by
      dsimp only [ψ, eSub]
      rw [Category.assoc, heSubι]
      exact SSet.Subcomplex.lift_ι (pStarProdPrecomp φh hφh Q.obj) _
    have hIso2 := (hSecIso Q).1
    have hIso1 := (hSecIso Q).2
    refine ⟨ψ, hψι, hIso2, hIso1, ?_⟩
    have _ : SSet.InnerFibration (pStarProdMarkedProj W₁ p₁ Q.obj) :=
      pStarProdMarkedProj_innerFibration W₁ p₁ Q.obj
    have _ : SSet.InnerFibration (vfMarkedPStarProdProj W₁ p₁ Q.obj) :=
      vfMarkedPStarProdProj_innerFibration W₁ p₁ Q.obj (pStarProdProj_arrowDom_innerFibration A Q)
    have _ : SSet.Quasicategory (pStarProd p₂ Q.obj) :=
      SSet.quasicategory_of_innerFibration (pStarProdProj p₂ Q.obj)
    have _ : SSet.Quasicategory (pStarProdMarked W₁ p₁ Q.obj : SSet.{u}) :=
      SSet.quasicategory_of_innerFibration (pStarProdMarkedProj W₁ p₁ Q.obj)
    have _ : SSet.Quasicategory (vfMarkedPStarProd W₁ p₁ Q.obj : SSet.{u}) :=
      SSet.quasicategory_of_innerFibration (vfMarkedPStarProdProj W₁ p₁ Q.obj)
    let eSubQ : (⟨(pStarProdMarked W₁ p₁ Q.obj : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ≅
        ⟨(vfMarkedPStarProd W₁ p₁ Q.obj : SSet.{u}), inferInstance⟩ :=
      { hom := ObjectProperty.homMk eSub.hom
        inv := ObjectProperty.homMk eSub.inv
        hom_inv_id := ObjectProperty.hom_ext SSet.Quasicategory eSub.hom_inv_id
        inv_hom_id := ObjectProperty.hom_ext SSet.Quasicategory eSub.inv_hom_id }
    exact IsBicategoricalEquivalence.comp hEqPM (isBicategoricalEquivalence_of_iso_iter eSubQ)

end SourceBaseChangePStarProd

/-! ## Section 4: Direct-DG `hIterFirst` & Wiring into `MetrizableDGDirectStabilityBridge` -/

section DirectDGIteratedArrowWiring

open MetrizableBoundedComplexes

/-- **Discharging `hIterFirst` from strict vertical localization + iterated left-roof
2-simplex factorization**. -/
theorem directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical_and_leftEdgeFactorization
    (hIterStrictVert : MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)))
    (hIterLeftFac : IterArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGArrowQCatEdgeMarking
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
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
  isWLocalizationEquivalence_of_verticalFiberLocalization_and_reflection
    (strictVerticalFiberEdgeMarking_le_pointwise
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGArrowQCatEdgeMarking)
    (arrowVertexBaseChangeFirstMap
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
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
        directDGQCat_invertsMarkedEdges))
    hIterStrictVert
    (directDG_iteratedSourceBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization hIterLeftFac)

/-- **Square-shape mapping localization wired from arrow localization + iterated strict-vertical
localization + iterated left-roof 2-simplex factorization**. -/
theorem directDG_mappingLocalization_squareShape_of_arrow_and_iteratedComponents
    (hArrow : MappingQuasicategoryLocalizationProperty
      (pointwiseEdgeMarking (Δ[1] : SSet.{1}) directDGQCatEdgeMarking)
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
    (hIterStrictVert : MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)))
    (hIterLeftFac : IterArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGArrowQCatEdgeMarking
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_squareShape_of_arrow_and_iteratedSourceFirstMap hArrow
    (directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical_and_leftEdgeFactorization
      hIterStrictVert hIterLeftFac)

/-- **End-to-end `StableSquareCalculus directDGEquivalenceForcingQCat`** wired through
`MetrizableDGDirectStabilityBridge.directDGEquivalenceForcing_stableSquareCalculus_of_components`,
discharging `hIterFirst` via iterated strict-vertical localization + iterated left-roof
2-simplex factorization. -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_iteratedComponents
    (strict : DirectDGStrictCornerInput)
    (hVertSource : MappingQuasicategoryLocalizationProperty
      (verticalSourceEdgeMarking directDGHomotopyCoherentNerveQCat.obj directDGQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGCoherentNerveToLocalizedQCatMap))
    (hPbFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PullbackCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.δ (0 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pullbackCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pullbackCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hPoFirst : IsWLocalizationEquivalence
      (pointwiseEdgeMarking PushoutCornerShape.{1} directDGQCatEdgeMarking)
      (pushoutBaseChangeEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2)) (SSet.stdSimplex.δ (1 : Fin 2))
        directDGQCatEdgeMarking directDGCoherentNerveToLocalizedQCatMap)
      (pushoutBaseChangeFirstMap pushoutCornerShape_isPushout.{1}
        directDGCoherentNerveToLocalizedQCatMap).hom
      (pushoutBaseChangeFirstMap_preservesMarking pushoutCornerShape_isPushout.{1}
        directDGQCat_invertsMarkedEdges))
    (hIterStrictVert : MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)))
    (hIterLeftFac : IterArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGArrowQCatEdgeMarking
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    StableSquareCalculus directDGEquivalenceForcingQCat :=
  directDGEquivalenceForcing_stableSquareCalculus_of_components
    strict hVertSource hPbFirst hPoFirst
    (directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical_and_leftEdgeFactorization
      hIterStrictVert hIterLeftFac)

end DirectDGIteratedArrowWiring

end LeanLCAExactChallenge.Infinity
