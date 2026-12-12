import LeanLCAExactChallenge.Infinity.Localization
import LeanLCAExactChallenge.Infinity.JoyalSlices
import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.CoherentNerveLeftMappingComparison
import LeanLCAExactChallenge.Infinity.MetrizableDGPathUnderSliceEquivalence

/-!
# Under-Slice Nerve Isomorphism, Marked Pushout Gluing, and Bisimplicial Diagonal Localization

This file establishes three general simplicial / quasicategorical ingredients used to discharge
the diagonal localization bridge for `dgPathSimp` under-slices:

1. **Section 1 (`UnderSliceNerveIso`)**: For any category `C` and object `K : C`, the canonical
   isomorphism of simplicial sets
   `underSliceNerveIso C K : underSlice (nerve C) (nerveEquiv.symm K) ≅ nerve (Under K)`
   compatible with the projections to `nerve C`.
2. **Section 2 (`MarkedLocalizationIsofibrationAndPushout`)**: Restriction along any monomorphism
   of simplicial sets induces a `QCatIsofibration` on marked functor quasicategories
   `Fun_W(-, Q)`, pushout squares of simplicial sets with pulled-back markings map to pullback
   squares of `Fun_W(-, Q)`, and pushout gluing preserves `W`-localization equivalences.
3. **Section 3 (`SimplexContractibilityAndBisimplicialDiagonal`)**: For any `n : ℕ` and marked
   simplicial set `(Y, W)`, the projection `Δ[n] × Y ⟶ Y` is a `W`-localization equivalence;
   bisimplicial diagonal infrastructure (`bisimplicialDiagonal`, `bisimplicialDiagonalMap`,
   `constBisimplicial`, `bisimplicialDiagonalConstIso`) and skeletal/tower gluing reductions.
-/

universe u v

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial MonoidalCategory

namespace LeanLCAExactChallenge.Infinity

/-! ## Section 1: Under-slice nerve isomorphism `underSlice (nerve C) K ≅ nerve (Under K)` -/

section UnderSliceNerveIso

open CoherentNerveMappingComparison

variable {C : Type (max u v)} [Category.{v} C]

/-- Extend an `n`-simplex `σ : Fin (n + 1) ⥤ Under K` to an `(n + 1)`-simplex
`Fin (n + 2) ⥤ C` by adjoining `K` at vertex `0` via the structure morphisms `(σ.obj i).hom`. -/
def underArrowToConeArrow (K : C) {n : ℕ} (σ : CategoryTheory.ComposableArrows (Under K) n) :
    CategoryTheory.ComposableArrows C (n + 1) where
  obj i := Fin.cases K (fun j ↦ (σ.obj j).right) i
  map {i j} hij := by
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases (fun _ ↦ 𝟙 K) (fun j' _ ↦ (σ.obj j').hom) j
    · refine Fin.cases (fun h ↦ False.elim (Nat.not_succ_le_zero i'.1 h.le))
        (fun j' h ↦ (σ.map (homOfLE (Nat.le_of_succ_le_succ h.le))).right) j
  map_id i := by
    refine Fin.cases rfl (fun i' ↦ ?_) i
    dsimp only [Fin.cases_succ]
    exact congrArg Under.Hom.right (σ.map_id i')
  map_comp {i j k} hij hjk := by
    revert hij hjk
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · refine Fin.cases (fun _ _ ↦ by change 𝟙 K = 𝟙 K ≫ 𝟙 K; simp)
          (fun k' _ _ ↦ by change (σ.obj k').hom = 𝟙 K ≫ (σ.obj k').hom; simp) k
      · refine Fin.cases (fun _ h ↦ False.elim (Nat.not_succ_le_zero j'.1 h.le))
          (fun k' _ hjk ↦ ?_) k
        dsimp only [Fin.cases_zero, Fin.cases_succ]
        exact (Under.w (σ.map (homOfLE (Nat.le_of_succ_le_succ hjk.le)))).symm
    · refine Fin.cases (fun h _ ↦ False.elim (Nat.not_succ_le_zero i'.1 h.le))
        (fun j' ↦ ?_) j
      refine Fin.cases (fun _ h ↦ False.elim (Nat.not_succ_le_zero j'.1 h.le))
        (fun k' _ _ ↦ ?_) k
      dsimp only [Fin.cases_succ]
      exact congrArg Under.Hom.right (σ.map_comp _ _)

lemma underArrowToConeArrow_obj_zero (K : C) {n : ℕ}
    (σ : CategoryTheory.ComposableArrows (Under K) n) :
    (underArrowToConeArrow K σ).obj 0 = K := rfl

lemma underArrowToConeArrow_obj_succ (K : C) {n : ℕ}
    (σ : CategoryTheory.ComposableArrows (Under K) n) (j : Fin (n + 1)) :
    (underArrowToConeArrow K σ).obj j.succ = (σ.obj j).right := rfl

lemma underArrowToConeArrow_map_zero_succ (K : C) {n : ℕ}
    (σ : CategoryTheory.ComposableArrows (Under K) n) (j : Fin (n + 1)) :
    (underArrowToConeArrow K σ).map (homOfLE (Fin.zero_le j.succ)) = (σ.obj j).hom := rfl

lemma underArrowToConeArrow_map_succ_succ (K : C) {n : ℕ}
    (σ : CategoryTheory.ComposableArrows (Under K) n) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (underArrowToConeArrow K σ).map (homOfLE (Fin.succ_le_succ_iff.mpr hij)) =
      (σ.map (homOfLE hij)).right := rfl

/-- Extract an `n`-simplex `Fin (n + 1) ⥤ Under K` from an `(n + 1)`-simplex `τ : Fin (n + 2) ⥤ C`
whose `0`-th vertex is `K`. -/
def coneArrowToUnderArrow (K : C) {n : ℕ} (τ : CategoryTheory.ComposableArrows C (n + 1))
    (h0 : τ.obj 0 = K) :
    CategoryTheory.ComposableArrows (Under K) n where
  obj i := Under.mk (eqToHom h0.symm ≫ τ.map (homOfLE (Fin.zero_le i.succ)))
  map {i j} hij :=
    Under.homMk (τ.map (homOfLE (Fin.succ_le_succ_iff.mpr hij.le))) (by
      dsimp only [Under.mk, StructuredArrow.mk]
      rw [Category.assoc, ← τ.map_comp]
      rfl)
  map_id i := by
    apply Under.UnderMorphism.ext
    exact τ.map_id i.succ
  map_comp {i j k} hij hjk := by
    apply Under.UnderMorphism.ext
    exact τ.map_comp _ _

lemma coneArrowToUnderArrow_underArrowToConeArrow (K : C) {n : ℕ}
    (σ : CategoryTheory.ComposableArrows (Under K) n) :
    coneArrowToUnderArrow K (underArrowToConeArrow K σ) rfl = σ := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · have hobj : (coneArrowToUnderArrow K (underArrowToConeArrow K σ) rfl).obj i =
        Under.mk (σ.obj i).hom := by
      dsimp only [coneArrowToUnderArrow, underArrowToConeArrow_map_zero_succ]
      congr 1
      exact Category.id_comp _
    rw [hobj]
    rcases σ.obj i with ⟨⟨⟨⟩⟩, right, hom⟩
    rfl
  · apply Under.UnderMorphism.ext
    dsimp only [coneArrowToUnderArrow, Under.homMk]
    have hc : ∀ {A B D : Under K} (f : A ⟶ B) (g : B ⟶ D), (f ≫ g).right = f.right ≫ g.right :=
      fun _ _ ↦ rfl
    have hr : ∀ {A B : Under K} (hA : A = B), (eqToHom hA).right = eqToHom (congrArg Comma.right hA) := by
      rintro A _ rfl; rfl
    erw [hc, hc, hr, hr]
    change (underArrowToConeArrow K σ).map (homOfLE (Fin.succ_le_succ_iff.mpr hij.le)) =
      eqToHom rfl ≫ (σ.map hij).right ≫ eqToHom rfl
    rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    exact underArrowToConeArrow_map_succ_succ K σ hij.le

lemma underArrowToConeArrow_coneArrowToUnderArrow (K : C) {n : ℕ}
    (τ : CategoryTheory.ComposableArrows C (n + 1)) (h0 : τ.obj 0 = K) :
    underArrowToConeArrow K (coneArrowToUnderArrow K τ h0) = τ := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · refine Fin.cases h0.symm (fun i' ↦ rfl) i
  · revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro hij
        have : hij = 𝟙 (0 : Fin (n + 2)) := Subsingleton.elim _ _
        subst this
        change 𝟙 K = eqToHom h0.symm ≫ τ.map (𝟙 0) ≫ eqToHom h0
        rw [τ.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      · intro _
        change eqToHom h0.symm ≫ τ.map (homOfLE (Fin.zero_le j'.succ)) =
          eqToHom h0.symm ≫ τ.map (homOfLE (Fin.zero_le j'.succ)) ≫ eqToHom rfl
        rw [eqToHom_refl, Category.comp_id]
    · refine Fin.cases (fun h ↦ False.elim (Nat.not_succ_le_zero i'.1 h.le)) (fun j' _ ↦ ?_) j
      change τ.map (homOfLE _) = eqToHom rfl ≫ τ.map (homOfLE _) ≫ eqToHom rfl
      rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

lemma underArrowToConeArrow_naturality (K : C) {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (σ : CategoryTheory.ComposableArrows (Under K) n) :
    (CategoryTheory.nerve C).map (initialAdjoinHom f).op (underArrowToConeArrow K σ) =
      underArrowToConeArrow K ((CategoryTheory.nerve (Under K)).map f.op σ) := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j hij ↦ ?_)
  · refine Fin.cases rfl (fun i' ↦ rfl) i
  · revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _
        change (underArrowToConeArrow K σ).map (homOfLE (Fin.zero_le 0)) =
          eqToHom rfl ≫ 𝟙 K ≫ eqToHom rfl
        rw [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      · intro _
        change (underArrowToConeArrow K σ).map (homOfLE (Fin.zero_le (f.toOrderHom j').succ)) =
          eqToHom rfl ≫ (σ.obj (f.toOrderHom j')).hom ≫ eqToHom rfl
        rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]; rfl
    · refine Fin.cases (fun h ↦ False.elim (Nat.not_succ_le_zero i'.1 h.le)) (fun j' hij ↦ ?_) j
      change (underArrowToConeArrow K σ).map
          (homOfLE (Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Nat.le_of_succ_le_succ hij.le)))) =
        eqToHom rfl ≫ (σ.map (homOfLE (f.toOrderHom.monotone (Nat.le_of_succ_le_succ hij.le)))).right ≫
          eqToHom rfl
      rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]; rfl

private lemma yonedaEquiv_stdSimplex_map_comp {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (g : SSet.stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ g) = X.map f.op (SSet.yonedaEquiv g) := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  have h := ConcreteCategory.congr_hom (g.naturality f.op) (SSet.stdSimplex.objEquiv.symm (𝟙 n))
  have hf : (SSet.stdSimplex.obj n).map f.op (SSet.stdSimplex.objEquiv.symm (𝟙 n)) =
      SSet.stdSimplex.objEquiv.symm f := by
    apply SSet.stdSimplex.objEquiv.injective
    exact Category.comp_id f
  change ConcreteCategory.hom (g.app (op m)) (SSet.stdSimplex.objEquiv.symm f) =
    ConcreteCategory.hom (X.map f.op) (ConcreteCategory.hom (g.app (op n)) (SSet.stdSimplex.objEquiv.symm (𝟙 n)))
  rw [← hf]
  exact h

private lemma yonedaEquiv_symm_map_eq {X : SSet.{u}} {m n : SimplexCategory}
    (f : m ⟶ n) (x : X.obj (op n)) :
    SSet.yonedaEquiv.symm (X.map f.op x) = SSet.stdSimplex.map f ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_stdSimplex_map_comp, Equiv.apply_symm_apply]

private lemma forgetAugmentation_fixedBaseDayConvolutionMapOfJoin
    {X K Q : SSet.{u}} (ψ : simplicialJoin X K ⟶ Q)
    (a : X ⟶ Q) (hleft : simplicialJoinLeftInclusion X K ≫ ψ = a) :
    forgetAugmentation.{u}.map (fixedBaseDayConvolutionMapOfJoin ψ a hleft).1 = ψ :=
  forgetAugmentation_augmentedJoinMapOfUnderlying X K Q ψ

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
  change ConcreteCategory.hom ((forgetAugmentation.{u}.map ψ.1).app (Opposite.op j))
      (ConcreteCategory.hom ((simplicialJoinLeftInclusion X K).app (Opposite.op j)) x) =
    ConcreteCategory.hom (a.app (Opposite.op j)) x
  exact (hlhs.symm.trans hstar).trans hrhs

/-- Helper: extract the `(n + 1)`-simplex of `nerve C` corresponding to an `n`-simplex of
`underSlice (nerve C) (nerveEquiv.symm K)`. -/
private noncomputable def underSliceSimplexToConeArrow (K : C) {n : ℕ}
    (x : (underSlice (CategoryTheory.nerve C)
      (CategoryTheory.nerveEquiv.symm K)).obj (op ⦋n⦌)) :
    { τ : CategoryTheory.ComposableArrows C (n + 1) // τ.obj 0 = K } := by
  let F0 := emptyAugmentation.{max u v}.obj (Δ[0] : SSet.{max u v})
  let GN := emptyAugmentation.{max u v}.obj (CategoryTheory.nerve C)
  let a0 := emptyAugmentation.{max u v}.map
    ((SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K))
  let cone := (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{max u v}) a0)
    (SSet.yonedaEquiv.symm x)
  let φ : (Δ[n + 1] : SSet.{max u v}) ⟶ CategoryTheory.nerve C :=
    (leftConeStdSimplexIso n).inv ≫ forgetAugmentation.{max u v}.map cone.1
  refine ⟨SSet.yonedaEquiv φ, ?_⟩
  have hleft : leftConeVertex n ≫ forgetAugmentation.{max u v}.map cone.1 =
      (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K) := by
    exact simplicialJoinLeftInclusion_comp_forgetAugmentation_of_fixedBase cone
  have h0 : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ φ =
      (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K) := by
    dsimp only [φ]
    rw [← leftConeVertex_comp_leftConeStdSimplexIso n, Category.assoc]
    erw [Iso.hom_inv_id_assoc]
    exact hleft
  have hy : (CategoryTheory.nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
      (SSet.yonedaEquiv φ) = CategoryTheory.nerveEquiv.symm K := by
    have h1 := congrArg SSet.yonedaEquiv h0
    rw [yonedaEquiv_stdSimplex_map_comp] at h1
    erw [Equiv.apply_symm_apply] at h1
    exact h1
  exact congrArg (fun (α : CategoryTheory.ComposableArrows C 0) ↦ α.obj 0) hy

/-- Helper: construct an `n`-simplex of `underSlice (nerve C) (nerveEquiv.symm K)` from an
`n`-simplex of `nerve (Under K)`. -/
private noncomputable def underArrowToUnderSliceSimplex (K : C) {n : ℕ}
    (σ : CategoryTheory.ComposableArrows (Under K) n) :
    (underSlice (CategoryTheory.nerve C)
      (CategoryTheory.nerveEquiv.symm K)).obj (op ⦋n⦌) := by
  let F0 := emptyAugmentation.{max u v}.obj (Δ[0] : SSet.{max u v})
  let GN := emptyAugmentation.{max u v}.obj (CategoryTheory.nerve C)
  let a0 := emptyAugmentation.{max u v}.map
    ((SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K))
  let φ : simplicialJoin (Δ[0] : SSet.{max u v}) (Δ[n] : SSet.{max u v}) ⟶
      CategoryTheory.nerve C :=
    (leftConeStdSimplexIso n).hom ≫
      (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (underArrowToConeArrow K σ)
  have hbase : leftConeVertex n ≫ φ =
      (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K) := by
    dsimp only [φ]
    rw [← Category.assoc, leftConeVertex_comp_leftConeStdSimplexIso n]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_stdSimplex_map_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j _ ↦ ?_)
    · have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
    · have hi : i = 0 := Fin.eq_zero i; have hj : j = 0 := Fin.eq_zero j; subst hi; subst hj
      have hmap : ∀ (α : CategoryTheory.ComposableArrows C 0) (u : (0 : Fin 1) ⟶ 0),
          α.map u = 𝟙 (α.obj 0) := fun α u ↦ by
        have hu : u = 𝟙 0 := Subsingleton.elim _ _
        rw [hu, α.map_id]
      erw [hmap]
      erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  let cone := fixedBaseDayConvolutionMapOfJoin φ
    ((SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K))
    hbase
  exact SSet.yonedaEquiv
    ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{max u v}) a0).symm cone)

private lemma underArrowToUnderSliceSimplex_coneArrowToUnderArrow (K : C) {n : ℕ}
    (x : (underSlice (CategoryTheory.nerve C)
      (CategoryTheory.nerveEquiv.symm K)).obj (op ⦋n⦌)) :
    underArrowToUnderSliceSimplex K (n := n)
      (coneArrowToUnderArrow K (underSliceSimplexToConeArrow K (n := n) x).1
        (underSliceSimplexToConeArrow K (n := n) x).2) = x := by
  let F0 := emptyAugmentation.{max u v}.obj (Δ[0] : SSet.{max u v})
  let GN := emptyAugmentation.{max u v}.obj (CategoryTheory.nerve C)
  let a0 := emptyAugmentation.{max u v}.map
    ((SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K))
  apply SSet.yonedaEquiv.symm.injective
  apply (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{max u v}) a0).injective
  apply Subtype.ext
  apply augmentedMapToEmptyAugmentation_ext
  dsimp only [underArrowToUnderSliceSimplex]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  erw [forgetAugmentation_fixedBaseDayConvolutionMapOfJoin]
  rw [underArrowToConeArrow_coneArrowToUnderArrow]
  dsimp only [underSliceSimplexToConeArrow]
  erw [Equiv.symm_apply_apply]
  erw [Iso.hom_inv_id_assoc]

/-- Forward comparison morphism `underSlice (nerve C) (nerveEquiv.symm K) ⟶ nerve (Under K)`. -/
noncomputable def underSliceNerveHom (C : Type (max u v)) [Category.{v} C] (K : C) :
    underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K) ⟶
      CategoryTheory.nerve (Under K) where
  app Δ := TypeCat.ofHom fun x ↦
    let p := underSliceSimplexToConeArrow K (n := Δ.unop.len) x
    coneArrowToUnderArrow K p.1 p.2
  naturality Δ₁ Δ₂ θ := by
        rcases Δ₁ with ⟨⟨m⟩⟩
        rcases Δ₂ with ⟨⟨n⟩⟩
        ext x
        let p₁ := underSliceSimplexToConeArrow K (n := m) x
        let p₂ := underSliceSimplexToConeArrow K (n := n)
          ((underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)).map θ x)
        have hcone : p₂.1 =
            (CategoryTheory.nerve C).map (initialAdjoinHom θ.unop).op p₁.1 := by
          let F0 := emptyAugmentation.{max u v}.obj (Δ[0] : SSet.{max u v})
          let GN := emptyAugmentation.{max u v}.obj (CategoryTheory.nerve C)
          let a0 := emptyAugmentation.{max u v}.map
            ((SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K))
          dsimp only [p₁, p₂, underSliceSimplexToConeArrow]
          have hpre := relativeDaySliceOverMapFixedBaseEquiv_precomp_fst F0 GN a0
            (SSet.stdSimplex.map θ.unop) (SSet.yonedaEquiv.symm x)
          have hyon : SSet.yonedaEquiv.symm
                ((underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)).map θ x) =
              SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x := by
            exact yonedaEquiv_symm_map_eq θ.unop x
          rw [hyon, hpre]
          erw [Functor.map_comp]
          have hjoin : forgetAugmentation.{max u v}.map
                ((augmentedDayTensorLeft F0).map
                  (emptyAugmentation.{max u v}.map (SSet.stdSimplex.map θ.unop))) =
              simplicialJoinMap (𝟙 (Δ[0] : SSet.{max u v})) (SSet.stdSimplex.map θ.unop) := by
            unfold F0 simplicialJoinMap augmentedDayTensorLeft
            rw [emptyAugmentation.map_id]
            rfl
          erw [hjoin]
          have hinv : (leftConeStdSimplexIso n).inv ≫
              simplicialJoinMap (𝟙 (Δ[0] : SSet.{max u v})) (SSet.stdSimplex.map θ.unop) =
              SSet.stdSimplex.map (initialAdjoinHom θ.unop) ≫
                (leftConeStdSimplexIso m).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, ← leftConeStdSimplexIso_map θ.unop,
              Category.assoc, Iso.hom_inv_id, Category.comp_id]
          erw [← Category.assoc, hinv, Category.assoc]
          exact yonedaEquiv_stdSimplex_map_comp _ _
        have hstep : ∀ (τ₁ : CategoryTheory.ComposableArrows C (m + 1))
            (h₁ : τ₁.obj 0 = K)
            (τ₂ : CategoryTheory.ComposableArrows C (n + 1))
            (h₂ : τ₂.obj 0 = K),
            τ₂ = (CategoryTheory.nerve C).map (initialAdjoinHom θ.unop).op τ₁ →
            coneArrowToUnderArrow K τ₂ h₂ =
              (CategoryTheory.nerve (Under K)).map θ (coneArrowToUnderArrow K τ₁ h₁) := by
          intro τ₁ h₁ τ₂ h₂ hτ
          have hback : underArrowToConeArrow K
                ((CategoryTheory.nerve (Under K)).map θ (coneArrowToUnderArrow K τ₁ h₁)) = τ₂ := by
            erw [← underArrowToConeArrow_naturality K θ.unop,
              underArrowToConeArrow_coneArrowToUnderArrow K τ₁ h₁, hτ]
          have heq : ∀ (α β : CategoryTheory.ComposableArrows C (n + 1))
              (hα : α.obj 0 = K) (hβ : β.obj 0 = K),
              α = β → coneArrowToUnderArrow K α hα = coneArrowToUnderArrow K β hβ := by
            rintro α _ hα hβ rfl; rfl
          exact (heq τ₂ _ h₂ rfl hback.symm).trans
            (coneArrowToUnderArrow_underArrowToConeArrow K _)
        exact hstep p₁.1 p₁.2 p₂.1 p₂.2 hcone

/-- Inverse comparison morphism `nerve (Under K) ⟶ underSlice (nerve C) (nerveEquiv.symm K)`. -/
noncomputable def underSliceNerveInv (C : Type (max u v)) [Category.{v} C] (K : C) :
    CategoryTheory.nerve (Under K) ⟶
      underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K) where
  app Δ := TypeCat.ofHom fun σ ↦ underArrowToUnderSliceSimplex K (n := Δ.unop.len) σ
  naturality Δ₁ Δ₂ θ := by
        rcases Δ₁ with ⟨⟨m⟩⟩
        rcases Δ₂ with ⟨⟨n⟩⟩
        ext σ
        let F0 := emptyAugmentation.{max u v}.obj (Δ[0] : SSet.{max u v})
        let GN := emptyAugmentation.{max u v}.obj (CategoryTheory.nerve C)
        let a0 := emptyAugmentation.{max u v}.map
          ((SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (CategoryTheory.nerveEquiv.symm K))
        apply SSet.yonedaEquiv.symm.injective
        apply (relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{max u v}) a0).injective
        apply Subtype.ext
        apply augmentedMapToEmptyAugmentation_ext
        have hyon : SSet.yonedaEquiv.symm
              ((underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)).map θ
                (underArrowToUnderSliceSimplex K (n := m) σ)) =
            SSet.stdSimplex.map θ.unop ≫
              SSet.yonedaEquiv.symm (underArrowToUnderSliceSimplex K (n := m) σ) := by
          exact yonedaEquiv_symm_map_eq θ.unop (underArrowToUnderSliceSimplex K (n := m) σ)
        change forgetAugmentation.{max u v}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{max u v}) a0)
              (SSet.yonedaEquiv.symm (underArrowToUnderSliceSimplex K (n := n)
                ((CategoryTheory.nerve (Under K)).map θ σ)))).1 =
          forgetAugmentation.{max u v}.map
            ((relativeDaySliceOverMapFixedBaseEquiv F0 GN (Δ[n] : SSet.{max u v}) a0)
              (SSet.yonedaEquiv.symm
                ((underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)).map θ
                  (underArrowToUnderSliceSimplex K (n := m) σ)))).1
        rw [hyon, relativeDaySliceOverMapFixedBaseEquiv_precomp_fst]
        dsimp only [underArrowToUnderSliceSimplex]
        rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply]
        erw [forgetAugmentation_fixedBaseDayConvolutionMapOfJoin]
        erw [Functor.map_comp]
        have hjoin : forgetAugmentation.{max u v}.map
              ((augmentedDayTensorLeft F0).map
                (emptyAugmentation.{max u v}.map (SSet.stdSimplex.map θ.unop))) =
            simplicialJoinMap (𝟙 (Δ[0] : SSet.{max u v})) (SSet.stdSimplex.map θ.unop) := by
          unfold F0 simplicialJoinMap augmentedDayTensorLeft
          rw [emptyAugmentation.map_id]
          rfl
        erw [hjoin]
        erw [forgetAugmentation_fixedBaseDayConvolutionMapOfJoin]
        have hmap : (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm
              (underArrowToConeArrow K ((CategoryTheory.nerve (Under K)).map θ σ)) =
            SSet.stdSimplex.map (initialAdjoinHom θ.unop) ≫
              (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (underArrowToConeArrow K σ) := by
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_stdSimplex_map_comp]
          erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact (underArrowToConeArrow_naturality K θ.unop σ).symm
        calc
          (leftConeStdSimplexIso n).hom ≫
              (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm
                (underArrowToConeArrow K ((CategoryTheory.nerve (Under K)).map θ σ))
              = ((leftConeStdSimplexIso n).hom ≫ SSet.stdSimplex.map (initialAdjoinHom θ.unop)) ≫
                  (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (underArrowToConeArrow K σ) := by
                rw [hmap, Category.assoc]
          _ = (simplicialJoinMap (𝟙 (Δ[0] : SSet.{max u v})) (SSet.stdSimplex.map θ.unop) ≫
                  (leftConeStdSimplexIso m).hom) ≫
                (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (underArrowToConeArrow K σ) := by
                rw [leftConeStdSimplexIso_map θ.unop]
          _ = simplicialJoinMap (𝟙 (Δ[0] : SSet.{max u v})) (SSet.stdSimplex.map θ.unop) ≫
                (leftConeStdSimplexIso m).hom ≫
                  (SSet.yonedaEquiv (X := CategoryTheory.nerve C)).symm (underArrowToConeArrow K σ) := by
                rw [Category.assoc]

private lemma underSliceNerveHom_app (C : Type (max u v)) [Category.{v} C] (K : C) {n : ℕ}
    (x : (underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)).obj (op ⦋n⦌)) :
    (underSliceNerveHom C K).app (op ⦋n⦌) x =
      coneArrowToUnderArrow K (underSliceSimplexToConeArrow K x).1
        (underSliceSimplexToConeArrow K x).2 := rfl

private lemma underSliceNerveInv_app (C : Type (max u v)) [Category.{v} C] (K : C) {n : ℕ}
    (σ : (CategoryTheory.nerve (Under K)).obj (op ⦋n⦌)) :
    (underSliceNerveInv C K).app (op ⦋n⦌) σ =
      underArrowToUnderSliceSimplex K σ := rfl

private lemma underSliceNerveHom_comp_inv (C : Type (max u v)) [Category.{v} C] (K : C) :
    underSliceNerveHom C K ≫ underSliceNerveInv C K =
      𝟙 (underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)) := by
  ext Δ x
  rcases Δ with ⟨⟨n⟩⟩
  change (underSliceNerveInv C K).app (op ⦋n⦌) ((underSliceNerveHom C K).app (op ⦋n⦌) x) = x
  erw [underSliceNerveHom_app, underSliceNerveInv_app]
  exact underArrowToUnderSliceSimplex_coneArrowToUnderArrow K x

private lemma underSliceNerveInv_comp_hom (C : Type (max u v)) [Category.{v} C] (K : C) :
    underSliceNerveInv C K ≫ underSliceNerveHom C K = 𝟙 _ := by
    ext Δ σ
    rcases Δ with ⟨⟨n⟩⟩
    let p := underSliceSimplexToConeArrow K (n := n)
      (underArrowToUnderSliceSimplex K (n := n) σ)
    have hp : p.1 = underArrowToConeArrow K σ := by
      dsimp only [p, underSliceSimplexToConeArrow, underArrowToUnderSliceSimplex]
      rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      erw [forgetAugmentation_fixedBaseDayConvolutionMapOfJoin]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      erw [Equiv.apply_symm_apply]
    change coneArrowToUnderArrow K p.1 p.2 = σ
    have heq : ∀ (τ₁ τ₂ : CategoryTheory.ComposableArrows C (n + 1))
        (h₁ : τ₁.obj 0 = K) (h₂ : τ₂.obj 0 = K),
        τ₁ = τ₂ → coneArrowToUnderArrow K τ₁ h₁ = coneArrowToUnderArrow K τ₂ h₂ := by
      rintro τ _ h₁ h₂ rfl; rfl
    exact (heq p.1 _ p.2 rfl hp).trans (coneArrowToUnderArrow_underArrowToConeArrow K σ)

/-- Canonical isomorphism `underSlice (nerve C) (nerveEquiv.symm K) ≅ nerve (Under K)` for any
category `C` and object `K : C`. -/
noncomputable def underSliceNerveIso (C : Type (max u v)) [Category.{v} C] (K : C) :
    underSlice (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K) ≅
      CategoryTheory.nerve (Under K) where
  hom := underSliceNerveHom C K
  inv := underSliceNerveInv C K
  hom_inv_id := underSliceNerveHom_comp_inv C K
  inv_hom_id := underSliceNerveInv_comp_hom C K
/-- The isomorphism `underSliceNerveIso C K` commutes with the canonical projections to `nerve C`. -/
theorem underSliceNerveIso_hom_comp_forget (C : Type (max u v)) [Category.{v} C] (K : C) :
    (underSliceNerveIso C K).hom ≫ CategoryTheory.nerveMap (Under.forget K) =
      underSliceProjection (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K) := by
  ext Δ x
  rcases Δ with ⟨⟨n⟩⟩
  let p := underSliceSimplexToConeArrow K (n := n) x
  have hproj : (underSliceProjection (CategoryTheory.nerve C)
        (CategoryTheory.nerveEquiv.symm K)).app (op ⦋n⦌) x =
      (CategoryTheory.nerve C).map (SimplexCategory.δ (0 : Fin (n + 2))).op p.1 := by
    apply SSet.yonedaEquiv.symm.injective
    have hlhs : SSet.yonedaEquiv.symm ((underSliceProjection (CategoryTheory.nerve C)
          (CategoryTheory.nerveEquiv.symm K)).app (op ⦋n⦌) x) =
        SSet.yonedaEquiv.symm x ≫
          underSliceProjection (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hlhs]
    erw [underSliceProjection_comp_eq_fixedBaseCone]
    dsimp only [p, underSliceSimplexToConeArrow]
    apply SSet.yonedaEquiv.injective
    erw [Equiv.apply_symm_apply]
    rw [← yonedaEquiv_stdSimplex_map_comp]
    congr 1
    rw [← simplicialJoinRightInclusion_leftConeStdSimplexIso n, Category.assoc]
    erw [Iso.hom_inv_id_assoc]
    rfl
  change (coneArrowToUnderArrow K p.1 p.2) ⋙ Under.forget K =
    (underSliceProjection (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)).app (op ⦋n⦌) x
  rw [hproj]
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun i j hij ↦ ?_)
  change p.1.map (homOfLE (Fin.succ_le_succ_iff.mpr hij.le)) =
    eqToHom rfl ≫ p.1.map (homOfLE (Fin.succ_le_succ_iff.mpr hij.le)) ≫ eqToHom rfl
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

theorem underSliceNerveIso_inv_comp_projection (C : Type (max u v)) [Category.{v} C] (K : C) :
    (underSliceNerveIso C K).inv ≫
        underSliceProjection (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K) =
      CategoryTheory.nerveMap (Under.forget K) := by
  rw [← underSliceNerveIso_hom_comp_forget C K, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end UnderSliceNerveIso

/-! ## Section 2: Marked `QCatIsofibration`s and Pushout Gluing for `W`-Localization Equivalences -/

section MarkedLocalizationIsofibrationAndPushout

/-- Any strict isomorphism in `SSet.QCat` is a bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_strictIso {A B : SSet.QCat.{u}} (e : A ≅ B) :
    IsBicategoricalEquivalence e.hom := by
  let _ : Category (A ⟶ A) := SSet.QCat.bicategory.homCategory A A
  let _ : Category (B ⟶ B) := SSet.QCat.bicategory.homCategory B B
  exact isBicategoricalEquivalence_of_twoIsos e.hom e.inv
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id)

/-- An isomorphism of marked simplicial sets induces a bicategorical equivalence on
`relativeInternalHomQCat`. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso
    {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (e : X ≅ Y)
    (hforw : ∀ s : X _⦋1⦌, WX.marked s → WY.marked (e.hom.app (op ⦋1⦌) s))
    (hback : ∀ s : Y _⦋1⦌, WY.marked s → WX.marked (e.inv.app (op ⦋1⦌) s))
    (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence (relativeInternalHomPrecompQCatOfMarking e.hom hforw Q) := by
  let F := relativeInternalHomPrecompQCatOfMarking e.hom hforw Q
  let G := relativeInternalHomPrecompQCatOfMarking e.inv hback Q
  have hFG : F ≫ G = 𝟙 _ := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    have hcomp : e.inv ≫ e.hom = 𝟙 Y := e.inv_hom_id
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WY Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking (e.inv ≫ e.hom)
        (fun s hs ↦ hforw _ (hback s hs)) Q ≫
        (relativeInternalHom WY Q.obj).ι =
      𝟙 (relativeInternalHom WY Q.obj : SSet.{u}) ≫ (relativeInternalHom WY Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, hcomp]
    simp [internalHomPrecomp]
  have hGF : G ≫ F = 𝟙 _ := by
    rw [relativeInternalHomPrecompQCatOfMarking_comp]
    have hcomp : e.hom ≫ e.inv = 𝟙 X := e.hom_inv_id
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
    change relativeInternalHomPrecompOfMarking (e.hom ≫ e.inv)
        (fun s hs ↦ hback _ (hforw s hs)) Q ≫
        (relativeInternalHom WX Q.obj).ι =
      𝟙 (relativeInternalHom WX Q.obj : SSet.{u}) ≫ (relativeInternalHom WX Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι, hcomp]
    simp [internalHomPrecomp]
  exact isBicategoricalEquivalence_of_strictIso
    { hom := F, inv := G, hom_inv_id := hFG, inv_hom_id := hGF }

/-- For any category `C`, object `K : C`, and edge marking `W` on `nerve C`, the under-slice nerve
comparison `(underSliceNerveIso C K).hom : underSlice (nerve C) K ⟶ nerve (Under K)` induces a
bicategorical equivalence on marked functor quasicategories for the pulled-back markings. -/
private lemma underSliceNerveIso_hom_preserves_pullback
    (C : Type (max u v)) [Category.{v} C] (K : C)
    (W : EdgeMarking (CategoryTheory.nerve C)) (e : (underSlice (CategoryTheory.nerve C)
      (CategoryTheory.nerveEquiv.symm K)) _⦋1⦌)
    (he : (pullbackEdgeMarking W
      (underSliceProjection (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K))).marked e) :
    (pullbackEdgeMarking W (CategoryTheory.nerveMap (Under.forget K))).marked
      ((underSliceNerveIso.{u, v} C K).hom.app (op ⦋1⦌) e) := by
  show W.marked ((CategoryTheory.nerveMap (Under.forget K)).app (op ⦋1⦌)
    ((underSliceNerveIso.{u, v} C K).hom.app (op ⦋1⦌) e))
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (underSliceNerveIso_hom_comp_forget.{u, v} C K) (op ⦋1⦌)) e
  simpa [NatTrans.comp_app] using (hcomp.symm ▸ he)

private lemma underSliceNerveIso_inv_preserves_pullback
    (C : Type (max u v)) [Category.{v} C] (K : C)
    (W : EdgeMarking (CategoryTheory.nerve C)) (e : (CategoryTheory.nerve (Under K)) _⦋1⦌)
    (he : (pullbackEdgeMarking W (CategoryTheory.nerveMap (Under.forget K))).marked e) :
    (pullbackEdgeMarking W
      (underSliceProjection (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K))).marked
      ((underSliceNerveIso.{u, v} C K).inv.app (op ⦋1⦌) e) := by
  show W.marked ((underSliceProjection (CategoryTheory.nerve C)
    (CategoryTheory.nerveEquiv.symm K)).app (op ⦋1⦌)
    ((underSliceNerveIso.{u, v} C K).inv.app (op ⦋1⦌) e))
  have hcomp := ConcreteCategory.congr_hom
    (NatTrans.congr_app (underSliceNerveIso_inv_comp_projection.{u, v} C K) (op ⦋1⦌)) e
  simpa [NatTrans.comp_app] using (hcomp.symm ▸ he)

theorem underSliceNerveIso_hom_isWLocalizationEquivalence
    (C : Type (max u v)) [Category.{v} C] (K : C)
    (W : EdgeMarking (CategoryTheory.nerve C)) (Q : SSet.QCat.{max u v}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking W
          (underSliceProjection (CategoryTheory.nerve C) (CategoryTheory.nerveEquiv.symm K)))
        (WY := pullbackEdgeMarking W (CategoryTheory.nerveMap (Under.forget K)))
        (underSliceNerveIso.{u, v} C K).hom
        (underSliceNerveIso_hom_preserves_pullback.{u, v} C K W)
        Q) := by
  exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iso
    (underSliceNerveIso.{u, v} C K)
    (underSliceNerveIso_hom_preserves_pullback.{u, v} C K W)
    (underSliceNerveIso_inv_preserves_pullback.{u, v} C K W)
    Q

/-- Helper: given a `J`-homotopy `l : nerve EquivalenceInterval ⟶ (ihom L).obj Q.obj` whose
vertex `0` inverts `WL`, its vertex `1` also inverts `WL`. -/
private lemma invertsMarkedEdges_at_one_of_equivalenceInterval
    {L : SSet.{u}} (WL : EdgeMarking L) (Q : SSet.QCat.{u})
    (l : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom L).obj Q.obj)
    (h0 : InvertsMarkedEdges WL
      (internalHomVertexMap L Q.obj
        (l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm EquivalenceInterval.zero)))) :
    InvertsMarkedEdges WL
      (internalHomVertexMap L Q.obj
        (l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm EquivalenceInterval.one))) := by
  let J := CategoryTheory.nerve EquivalenceInterval.{u}
  let H : L ⊗ J ⟶ Q.obj := MonoidalClosed.uncurry l
  let F0 : L ⟶ Q.obj :=
    internalHomVertexMap L Q.obj
      (l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm EquivalenceInterval.zero))
  let F1 : L ⟶ Q.obj :=
    internalHomVertexMap L Q.obj
      (l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm EquivalenceInterval.one))
  let α : equivalenceIntervalZero.{u} ⟶ equivalenceIntervalOne.{u} :=
    equivalenceIntervalForward.{u}
  have hH_const : ∀ (c : EquivalenceInterval.{u}) (U : SimplexCategoryᵒᵖ) (x : L.obj U),
      H.app U (x, J.map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (CategoryTheory.nerveEquiv.symm c)) =
        (internalHomVertexMap L Q.obj
          (l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm c))).app U x := by
    intro c U x
    change ((ihom.ev L).app Q.obj).app U
        (x, l.app U (J.map (SimplexCategory.const U.unop ⦋0⦌ 0).op
          (CategoryTheory.nerveEquiv.symm c))) = _
    rw [NatTrans.naturality_apply l (SimplexCategory.const U.unop ⦋0⦌ 0).op
      (CategoryTheory.nerveEquiv.symm c)]
    rfl
  intro e he
  let x₀ : L _⦋0⦌ := L.δ (1 : Fin 2) e
  let x₁ : L _⦋0⦌ := L.δ (0 : Fin 2) e
  -- Build two 2-simplices in `L ⊗ J` witnessing `F0(e) ≫ α(x₁) = diag = α(x₀) ≫ F1(e)` in `ho(Q)`.
  let eDeg0 : L _⦋2⦌ := L.map (SimplexCategory.σ (0 : Fin 2)).op e
  let eDeg1 : L _⦋2⦌ := L.map (SimplexCategory.σ (1 : Fin 2)).op e
  let jLow : J _⦋2⦌ :=
    CategoryTheory.ComposableArrows.mk₂ (𝟙 (EquivalenceInterval.zero : EquivalenceInterval.{u})) α
  let jHigh : J _⦋2⦌ :=
    CategoryTheory.ComposableArrows.mk₂ α (𝟙 (EquivalenceInterval.one : EquivalenceInterval.{u}))
  let σLow : Q.obj _⦋2⦌ := H.app (op ⦋2⦌) (eDeg1, jLow)
  let σHigh : Q.obj _⦋2⦌ := H.app (op ⦋2⦌) (eDeg0, jHigh)
  -- Helper: the vertical edge at any vertex `x : L _⦋0⦌` along `α` is an equivalence in `Q.obj`.
  have hα_edge : ∀ (x : L _⦋0⦌),
      EdgeIsEquivalence (SSet.Edge.mk'
        (H.app (op ⦋1⦌) (L.map (SimplexCategory.σ (0 : Fin 1)).op x,
          (CategoryTheory.nerve.edgeMk α).edge))) := by
    intro x
    let incl : J ⟶ L ⊗ J :=
      CartesianMonoidalCategory.lift (SSet.const x) (𝟙 J)
    have h1 : EdgeIsEquivalence ((CategoryTheory.nerve.edgeMk α).map (incl ≫ H)) :=
      (edgeIsEquivalence_nerve_of_isIso α).map (incl ≫ H)
    have hedge : ((CategoryTheory.nerve.edgeMk α).map (incl ≫ H)).edge =
        H.app (op ⦋1⦌) (L.map (SimplexCategory.σ (0 : Fin 1)).op x,
          (CategoryTheory.nerve.edgeMk α).edge) := by
      change H.app (op ⦋1⦌) ((SSet.const x).app (op ⦋1⦌) (CategoryTheory.nerve.edgeMk α).edge,
        (CategoryTheory.nerve.edgeMk α).edge) = _
      have hσ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
        ext j; fin_cases j <;> rfl
      congr 1
      change (L.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, (CategoryTheory.nerve.edgeMk α).edge) = _
      rw [hσ]
    have hsrc : Q.obj.δ 1 (H.app (op ⦋1⦌) (L.map (SimplexCategory.σ (0 : Fin 1)).op x,
        (CategoryTheory.nerve.edgeMk α).edge)) =
        (incl ≫ H).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalZero) :=
      (congrArg (Q.obj.δ 1) hedge).symm.trans
        ((CategoryTheory.nerve.edgeMk α).map (incl ≫ H)).src_eq
    have htgt : Q.obj.δ 0 (H.app (op ⦋1⦌) (L.map (SimplexCategory.σ (0 : Fin 1)).op x,
        (CategoryTheory.nerve.edgeMk α).edge)) =
        (incl ≫ H).app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm equivalenceIntervalOne) :=
      (congrArg (Q.obj.δ 0) hedge).symm.trans
        ((CategoryTheory.nerve.edgeMk α).map (incl ≫ H)).tgt_eq
    have hcast := h1.castEndpoints hsrc htgt
    have heq : SSet.Edge.castEndpoints hsrc htgt ((CategoryTheory.nerve.edgeMk α).map (incl ≫ H)) =
        SSet.Edge.mk' (H.app (op ⦋1⦌) (L.map (SimplexCategory.σ (0 : Fin 1)).op x,
          (CategoryTheory.nerve.edgeMk α).edge)) := by
      apply SSet.Edge.ext
      rw [SSet.Edge.castEndpoints_edge]
      exact hedge
    exact heq ▸ hcast
  -- Compute the 3 faces of `σLow` and `σHigh` via naturality of `H`.
  have hLow2 : Q.obj.δ (2 : Fin 3) σLow = F0.app (op ⦋1⦌) e := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (2 : Fin 3)).op
      ((eDeg1, jLow) : (L ⊗ J).obj (op ⦋2⦌))
    change Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op (H.app (op ⦋2⦌) (eDeg1, jLow)) = _
    rw [← hnat]
    have hL : L.map (SimplexCategory.δ (2 : Fin 3)).op eDeg1 = e := by
      dsimp only [eDeg1]
      rw [← ConcreteCategory.comp_apply, ← L.map_comp, ← op_comp]
      have hΔ : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext j; fin_cases j <;> rfl
      rw [hΔ]; simp
    have hJ : J.map (SimplexCategory.δ (2 : Fin 3)).op jLow =
        J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (CategoryTheory.nerveEquiv.symm EquivalenceInterval.zero) := by
      apply ComposableArrows.ext
      · intro i hi; exact (Subsingleton.elim (α := PUnit) _ _)
      · intro i; fin_cases i <;> rfl
    change H.app (op ⦋1⦌) (L.map (SimplexCategory.δ (2 : Fin 3)).op eDeg1,
      J.map (SimplexCategory.δ (2 : Fin 3)).op jLow) = _
    rw [hL, hJ]
    exact hH_const EquivalenceInterval.zero (op ⦋1⦌) e
  have hLow0 : Q.obj.δ (0 : Fin 3) σLow =
      H.app (op ⦋1⦌) (L.map (SimplexCategory.σ (0 : Fin 1)).op x₁,
        (CategoryTheory.nerve.edgeMk α).edge) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (0 : Fin 3)).op
      ((eDeg1, jLow) : (L ⊗ J).obj (op ⦋2⦌))
    change Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op (H.app (op ⦋2⦌) (eDeg1, jLow)) = _
    rw [← hnat]
    have hL : L.map (SimplexCategory.δ (0 : Fin 3)).op eDeg1 =
        L.map (SimplexCategory.σ (0 : Fin 1)).op x₁ := by
      dsimp only [eDeg1, x₁]
      change (L.map (SimplexCategory.σ (1 : Fin 2)).op ≫ L.map (SimplexCategory.δ (0 : Fin 3)).op) e =
        (L.map (SimplexCategory.δ (0 : Fin 2)).op ≫ L.map (SimplexCategory.σ (0 : Fin 1)).op) e
      rw [← L.map_comp, ← L.map_comp, ← op_comp, ← op_comp]
      have hΔ : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2) := by
        ext j; fin_cases j <;> rfl
      rw [hΔ]
    have hJ : J.map (SimplexCategory.δ (0 : Fin 3)).op jLow =
        (CategoryTheory.nerve.edgeMk α).edge := by
      apply ComposableArrows.ext
      · intro i hi; exact (Subsingleton.elim (α := PUnit) _ _)
      · intro i; fin_cases i <;> rfl
    change H.app (op ⦋1⦌) (L.map (SimplexCategory.δ (0 : Fin 3)).op eDeg1,
      J.map (SimplexCategory.δ (0 : Fin 3)).op jLow) = _
    rw [hL, hJ]
  have hHigh0 : Q.obj.δ (0 : Fin 3) σHigh = F1.app (op ⦋1⦌) e := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (0 : Fin 3)).op
      ((eDeg0, jHigh) : (L ⊗ J).obj (op ⦋2⦌))
    change Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op (H.app (op ⦋2⦌) (eDeg0, jHigh)) = _
    rw [← hnat]
    have hL : L.map (SimplexCategory.δ (0 : Fin 3)).op eDeg0 = e := by
      dsimp only [eDeg0]
      rw [← ConcreteCategory.comp_apply, ← L.map_comp, ← op_comp]
      have hΔ : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext j; fin_cases j <;> rfl
      rw [hΔ]; simp
    have hJ : J.map (SimplexCategory.δ (0 : Fin 3)).op jHigh =
        J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
          (CategoryTheory.nerveEquiv.symm EquivalenceInterval.one) := by
      apply ComposableArrows.ext
      · intro i hi; exact (Subsingleton.elim (α := PUnit) _ _)
      · intro i; fin_cases i <;> rfl
    change H.app (op ⦋1⦌) (L.map (SimplexCategory.δ (0 : Fin 3)).op eDeg0,
      J.map (SimplexCategory.δ (0 : Fin 3)).op jHigh) = _
    rw [hL, hJ]
    exact hH_const EquivalenceInterval.one (op ⦋1⦌) e
  have hHigh2 : Q.obj.δ (2 : Fin 3) σHigh =
      H.app (op ⦋1⦌) (L.map (SimplexCategory.σ (0 : Fin 1)).op x₀,
        (CategoryTheory.nerve.edgeMk α).edge) := by
    have hnat := NatTrans.naturality_apply H (SimplexCategory.δ (2 : Fin 3)).op
      ((eDeg0, jHigh) : (L ⊗ J).obj (op ⦋2⦌))
    change Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op (H.app (op ⦋2⦌) (eDeg0, jHigh)) = _
    rw [← hnat]
    have hL : L.map (SimplexCategory.δ (2 : Fin 3)).op eDeg0 =
        L.map (SimplexCategory.σ (0 : Fin 1)).op x₀ := by
      dsimp only [eDeg0, x₀]
      change (L.map (SimplexCategory.σ (0 : Fin 2)).op ≫ L.map (SimplexCategory.δ (2 : Fin 3)).op) e =
        (L.map (SimplexCategory.δ (1 : Fin 2)).op ≫ L.map (SimplexCategory.σ (0 : Fin 1)).op) e
      rw [← L.map_comp, ← L.map_comp, ← op_comp, ← op_comp]
      have hΔ : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
          SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
        ext j; fin_cases j <;> rfl
      rw [hΔ]
    have hJ : J.map (SimplexCategory.δ (2 : Fin 3)).op jHigh =
        (CategoryTheory.nerve.edgeMk α).edge := by
      apply ComposableArrows.ext
      · intro i hi; exact (Subsingleton.elim (α := PUnit) _ _)
      · intro i; fin_cases i <;> rfl
    change H.app (op ⦋1⦌) (L.map (SimplexCategory.δ (2 : Fin 3)).op eDeg0,
      J.map (SimplexCategory.δ (2 : Fin 3)).op jHigh) = _
    rw [hL, hJ]
  have hDiag : Q.obj.δ (1 : Fin 3) σLow = Q.obj.δ (1 : Fin 3) σHigh := by
    have hnat1 := NatTrans.naturality_apply H (SimplexCategory.δ (1 : Fin 3)).op
      ((eDeg1, jLow) : (L ⊗ J).obj (op ⦋2⦌))
    have hnat2 := NatTrans.naturality_apply H (SimplexCategory.δ (1 : Fin 3)).op
      ((eDeg0, jHigh) : (L ⊗ J).obj (op ⦋2⦌))
    change Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op (H.app (op ⦋2⦌) (eDeg1, jLow)) =
      Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op (H.app (op ⦋2⦌) (eDeg0, jHigh))
    rw [← hnat1, ← hnat2]
    have hL1 : L.map (SimplexCategory.δ (1 : Fin 3)).op eDeg1 = e := by
      dsimp only [eDeg1]
      rw [← ConcreteCategory.comp_apply, ← L.map_comp, ← op_comp]
      have hΔ : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext j; fin_cases j <;> rfl
      rw [hΔ]; simp
    have hL2 : L.map (SimplexCategory.δ (1 : Fin 3)).op eDeg0 = e := by
      dsimp only [eDeg0]
      rw [← ConcreteCategory.comp_apply, ← L.map_comp, ← op_comp]
      have hΔ : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
        ext j; fin_cases j <;> rfl
      rw [hΔ]; simp
    have hJ1 : J.map (SimplexCategory.δ (1 : Fin 3)).op jLow =
        (CategoryTheory.nerve.edgeMk α).edge := by
      apply ComposableArrows.ext
      · intro i hi; exact (Subsingleton.elim (α := PUnit) _ _)
      · intro i; fin_cases i <;> rfl
    have hJ2 : J.map (SimplexCategory.δ (1 : Fin 3)).op jHigh =
        (CategoryTheory.nerve.edgeMk α).edge := by
      apply ComposableArrows.ext
      · intro i hi; exact (Subsingleton.elim (α := PUnit) _ _)
      · intro i; fin_cases i <;> rfl
    change H.app (op ⦋1⦌) (L.map (SimplexCategory.δ (1 : Fin 3)).op eDeg1,
        J.map (SimplexCategory.δ (1 : Fin 3)).op jLow) =
      H.app (op ⦋1⦌) (L.map (SimplexCategory.δ (1 : Fin 3)).op eDeg0,
        J.map (SimplexCategory.δ (1 : Fin 3)).op jHigh)
    rw [hL1, hL2, hJ1, hJ2]
  -- Now apply 2-out-of-3 in the homotopy category of `Q.obj`.
  have hF0e : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σLow)) := by
    have h := h0 e he
    have heq : ((SSet.Edge.mk' e).map F0).edge = Q.obj.δ (2 : Fin 3) σLow := hLow2.symm
    have hsrcF0 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σLow) = F0.app (op ⦋0⦌) (L.δ 1 e) :=
      (congrArg (Q.obj.δ 1) heq).symm.trans ((SSet.Edge.mk' e).map F0).src_eq
    have htgtF0 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (2 : Fin 3) σLow) = F0.app (op ⦋0⦌) (L.δ 0 e) :=
      (congrArg (Q.obj.δ 0) heq).symm.trans ((SSet.Edge.mk' e).map F0).tgt_eq
    have hcast := h.castEndpoints hsrcF0 htgtF0
    have hE : SSet.Edge.castEndpoints hsrcF0 htgtF0 ((SSet.Edge.mk' e).map F0) =
        SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σLow) := by
      apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; exact heq
    exact hE ▸ hcast
  have hα1 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σLow)) := by
    rw [hLow0]; exact hα_edge x₁
  have hα0 : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σHigh)) := by
    rw [hHigh2]; exact hα_edge x₀
  -- From `σLow`, `δ 1 σLow` is a composite of two equivalences, hence an equivalence.
  have hLow_02 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (2 : Fin 3) σLow) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (0 : Fin 3) σLow) := by
    change (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op) σLow =
      (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op) σLow
    rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp]
    have hΔ : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      ext j; fin_cases j; rfl
    rw [hΔ]
  have hLow_12 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σLow) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σLow) := by
    change (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op) σLow =
      (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op) σLow
    rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp]
    have hΔ : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext j; fin_cases j; rfl
    rw [hΔ]
  have hLow_00 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σLow) =
      Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σLow) := by
    change (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op) σLow =
      (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op) σLow
    rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp]
    have hΔ : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext j; fin_cases j; rfl
    rw [hΔ]
  have hLowComp : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σLow))
      (SSet.Edge.castEndpoints hLow_02 rfl (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σLow)))
      (SSet.Edge.castEndpoints hLow_12 hLow_00
        (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σLow))) :=
    { simplex := σLow
      d₂ := rfl
      d₀ := by rw [SSet.Edge.toTruncated_edge, SSet.Edge.castEndpoints_edge]; rfl
      d₁ := by rw [SSet.Edge.toTruncated_edge, SSet.Edge.castEndpoints_edge]; rfl }
  have hDiagIso : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σLow)) := by
    have h := EdgeIsEquivalence.comp hLowComp hF0e (hα1.castEndpoints _ _)
    have h' := h.castEndpoints hLow_12.symm hLow_00.symm
    have hE : SSet.Edge.castEndpoints hLow_12.symm hLow_00.symm
        (SSet.Edge.castEndpoints hLow_12 hLow_00
          (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σLow))) =
        SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σLow) := by
      apply SSet.Edge.ext; simp
    exact hE ▸ h'
  -- From `σHigh`, `δ 2 σHigh ≫ δ 0 σHigh = δ 1 σHigh` in the homotopy category, so `δ 0 σHigh` is iso.
  have hHigh_02 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (2 : Fin 3) σHigh) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (0 : Fin 3) σHigh) := by
    change (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op) σHigh =
      (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op) σHigh
    rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp]
    have hΔ : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      ext j; fin_cases j; rfl
    rw [hΔ]
  have hHigh_12 : Q.obj.δ (1 : Fin 2) (Q.obj.δ (2 : Fin 3) σHigh) =
      Q.obj.δ (1 : Fin 2) (Q.obj.δ (1 : Fin 3) σHigh) := by
    change (Q.obj.map (SimplexCategory.δ (2 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op) σHigh =
      (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (1 : Fin 2)).op) σHigh
    rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp]
    have hΔ : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext j; fin_cases j; rfl
    rw [hΔ]
  have hHigh_00 : Q.obj.δ (0 : Fin 2) (Q.obj.δ (0 : Fin 3) σHigh) =
      Q.obj.δ (0 : Fin 2) (Q.obj.δ (1 : Fin 3) σHigh) := by
    change (Q.obj.map (SimplexCategory.δ (0 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op) σHigh =
      (Q.obj.map (SimplexCategory.δ (1 : Fin 3)).op ≫
        Q.obj.map (SimplexCategory.δ (0 : Fin 2)).op) σHigh
    rw [← Q.obj.map_comp, ← Q.obj.map_comp, ← op_comp, ← op_comp]
    have hΔ : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext j; fin_cases j; rfl
    rw [hΔ]
  let eHigh0 := SSet.Edge.castEndpoints hHigh_02 rfl
    (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σHigh))
  let eHigh1 := SSet.Edge.castEndpoints hHigh_12 hHigh_00
    (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σHigh))
  have hHighComp : SSet.Edge.CompStruct
      (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σHigh))
      eHigh0 eHigh1 :=
    { simplex := σHigh
      d₂ := rfl
      d₀ := by rw [SSet.Edge.toTruncated_edge, SSet.Edge.castEndpoints_edge]; rfl
      d₁ := by rw [SSet.Edge.toTruncated_edge, SSet.Edge.castEndpoints_edge]; rfl }
  have hDiagHigh : EdgeIsEquivalence eHigh1 := by
    have h' : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (1 : Fin 3) σHigh)) := by
      rw [← hDiag]; exact hDiagIso
    exact h'.castEndpoints _ _
  have hcomp_eq := SSet.Truncated.HomotopyCategory.homMk_comp_homMk hHighComp.toTruncated
  have hIsoHigh0 : EdgeIsEquivalence eHigh0 := by
    change IsIso (SSet.Truncated.HomotopyCategory.homMk _)
    have _ : IsIso (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σHigh)).toTruncated) := hα0
    have _ : IsIso (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σHigh)).toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk eHigh0.toTruncated) := by
      rw [hcomp_eq]; exact hDiagHigh
    exact IsIso.of_isIso_comp_left
      (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' (Q.obj.δ (2 : Fin 3) σHigh)).toTruncated)
      (SSet.Truncated.HomotopyCategory.homMk eHigh0.toTruncated)
  have hF1e : EdgeIsEquivalence (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σHigh)) := by
    have h := hIsoHigh0.castEndpoints hHigh_02.symm rfl
    have hE : SSet.Edge.castEndpoints hHigh_02.symm rfl eHigh0 =
        SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σHigh) := by
      apply SSet.Edge.ext; simp [eHigh0]
    exact hE ▸ h
  have hE1 : SSet.Edge.castEndpoints
      (by rw [hHigh0]; exact NatTrans.naturality_apply F1 (SimplexCategory.δ (1 : Fin 2)).op e)
      (by rw [hHigh0]; exact NatTrans.naturality_apply F1 (SimplexCategory.δ (0 : Fin 2)).op e)
      (SSet.Edge.mk' (Q.obj.δ (0 : Fin 3) σHigh)) = (SSet.Edge.mk' e).map F1 := by
    apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; exact hHigh0
  exact hE1 ▸ (hF1e.castEndpoints _ _)

/-- Restriction along any marking-preserving monomorphism of simplicial sets induces a
`QCatIsofibration` on marked functor quasicategories `Fun_W(-, Q)`. -/
theorem qcatIsofibration_relativeInternalHomPrecomp_of_mono
    {K L : SSet.{u}} {WK : EdgeMarking K} {WL : EdgeMarking L}
    (i : K ⟶ L) [Mono i]
    (hi : ∀ e : K _⦋1⦌, WK.marked e → WL.marked (i.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u}) :
    QCatIsofibration (relativeInternalHomPrecompOfMarking i hi Q) := by
  let p := relativeInternalHomPrecompOfMarking i hi Q
  let ιL := (relativeInternalHom WL Q.obj).ι
  let ιK := (relativeInternalHom WK Q.obj).ι
  have hqcat := qcatIsofibration_functorQCatRestriction i Q
  refine ⟨?_, ?_⟩
  · -- Inner fibration: every vertex of `Δ[n]` (`n ≥ 2`) already lies in `Λ[n, k]`.
    rw [SSet.innerFibration_iff]
    intro X Y f hf
    obtain @⟨n, k, hk0, hkn⟩ := hf
    constructor
    intro u v sq
    have hsq_amb : CommSq (u ≫ ιL) (SSet.horn (n + 2) k).ι
        (internalHomPrecomp i Q.obj) (v ≫ ιK) := by
      constructor
      rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι i hi Q,
        ← Category.assoc, sq.w, Category.assoc]
    have _ : HasLiftingProperty (SSet.horn (n + 2) k).ι (internalHomPrecomp i Q.obj) :=
      hqcat.innerFibration.mem _ (SSet.horn_ι_mem_innerHornInclusions hk0 hkn)
    let l : (Δ[n + 2] : SSet.{u}) ⟶ (ihom L).obj Q.obj := hsq_amb.lift
    let lRel : (Δ[n + 2] : SSet.{u}) ⟶ (relativeInternalHom WL Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift l (by
        rintro U _ ⟨s, rfl⟩ j
        rw [← NatTrans.naturality_apply l (SimplexCategory.const ⦋0⦌ U.unop j).op s]
        let v0 : (Δ[n + 2] : SSet.{u}) _⦋0⦌ :=
          (Δ[n + 2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop j).op s
        have hmem : v0 ∈ (SSet.horn (n + 2) k).obj (op ⦋0⦌) := by
          rw [SSet.horn_obj_zero]; trivial
        let vHorn : (SSet.horn (n + 2) k : SSet.{u}) _⦋0⦌ := ⟨v0, hmem⟩
        have hl_eq : l.app (op ⦋0⦌) v0 =
            (u ≫ ιL).app (op ⦋0⦌) vHorn := by
          have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app hsq_amb.fac_left (op ⦋0⦌)) vHorn
          exact hfac
        rw [hl_eq]
        exact (u.app (op ⦋0⦌) vHorn).property 0)
    refine ⟨⟨{ l := lRel, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (cancel_mono ιL).1
      rw [Category.assoc, show lRel ≫ ιL = l from SSet.Subcomplex.lift_ι l _]
      exact hsq_amb.fac_left
    · apply (cancel_mono ιK).1
      rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
        show lRel ≫ (relativeInternalHom WL Q.obj).ι = l from SSet.Subcomplex.lift_ι l _]
      exact hsq_amb.fac_right
  · -- Lifting against `equivalenceIntervalZeroInclusion`: `J`-homotopies preserve marked inversion.
    constructor
    intro u v sq
    have hsq_amb : CommSq (u ≫ ιL) equivalenceIntervalZeroInclusion.{u}
        (internalHomPrecomp i Q.obj) (v ≫ ιK) := by
      constructor
      rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι i hi Q,
        ← Category.assoc, sq.w, Category.assoc]
    have _ : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (internalHomPrecomp i Q.obj) :=
      hqcat.liftEquivInterval
    let l : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom L).obj Q.obj := hsq_amb.lift
    have h0_inv : InvertsMarkedEdges WL
        (internalHomVertexMap L Q.obj
          (l.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm EquivalenceInterval.zero))) := by
      have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app hsq_amb.fac_left (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      have hz : equivalenceIntervalZeroInclusion.{u}.app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
          CategoryTheory.nerveEquiv.symm EquivalenceInterval.zero := rfl
      rw [← hz]
      change InvertsMarkedEdges WL (internalHomVertexMap L Q.obj
        ((equivalenceIntervalZeroInclusion.{u} ≫ l).app (op ⦋0⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))))
      rw [hfac]
      exact (u.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).property 0
    let lRel : CategoryTheory.nerve EquivalenceInterval.{u} ⟶
        (relativeInternalHom WL Q.obj : SSet.{u}) :=
      SSet.Subcomplex.lift l (by
        rintro U _ ⟨s, rfl⟩ j
        rw [← NatTrans.naturality_apply l (SimplexCategory.const ⦋0⦌ U.unop j).op s]
        let vJ : (CategoryTheory.nerve EquivalenceInterval.{u}) _⦋0⦌ :=
          (CategoryTheory.nerve EquivalenceInterval.{u}).map
            (SimplexCategory.const ⦋0⦌ U.unop j).op s
        change InvertsMarkedEdges WL (internalHomVertexMap L Q.obj (l.app (op ⦋0⦌) vJ))
        obtain ⟨c, hc⟩ := CategoryTheory.nerveEquiv.symm.surjective vJ
        rw [← hc]
        cases c with
        | zero => exact h0_inv
        | one => exact invertsMarkedEdges_at_one_of_equivalenceInterval WL Q l h0_inv)
    refine ⟨⟨{ l := lRel, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (cancel_mono ιL).1
      rw [Category.assoc, show lRel ≫ ιL = l from SSet.Subcomplex.lift_ι l _]
      exact hsq_amb.fac_left
    · apply (cancel_mono ιK).1
      rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc,
        show lRel ≫ (relativeInternalHom WL Q.obj).ι = l from SSet.Subcomplex.lift_ι l _]
      exact hsq_amb.fac_right

/-- A pushout square in `SSet.{u}` equipped with edge markings pulled back from the pushout
vertex `D` maps under `relativeInternalHom (-, Q)` to a pullback square in `SSet.{u}`. -/
theorem relativeInternalHom_isPullback_of_isPushout
    {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {i' : B ⟶ D} {g' : C ⟶ D}
    (hpo : IsPushout f g i' g')
    (WD : EdgeMarking D) (Q : SSet.QCat.{u}) :
    let WB := pullbackEdgeMarking WD i'
    let WC := pullbackEdgeMarking WD g'
    let WA := pullbackEdgeMarking WD (f ≫ i')
    have hf : ∀ e : A _⦋1⦌, WA.marked e → WB.marked (f.app (op ⦋1⦌) e) := fun _ he ↦ he
    have hg : ∀ e : A _⦋1⦌, WA.marked e → WC.marked (g.app (op ⦋1⦌) e) := fun e he ↦ by
      change WD.marked ((g ≫ g').app (op ⦋1⦌) e)
      rw [← hpo.w]; exact he
    IsPullback
      (relativeInternalHomPrecompOfMarking (WX := WB) (WY := WD) i' (fun _ h ↦ h) Q)
      (relativeInternalHomPrecompOfMarking (WX := WC) (WY := WD) g' (fun _ h ↦ h) Q)
      (relativeInternalHomPrecompOfMarking (WX := WA) (WY := WB) f hf Q)
      (relativeInternalHomPrecompOfMarking (WX := WA) (WY := WC) g hg Q) := by
  intro WB WC WA hf hg
  have hcomm :
      relativeInternalHomPrecompOfMarking (WX := WB) (WY := WD) i' (fun _ h ↦ h) Q ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WB) f hf Q =
      relativeInternalHomPrecompOfMarking (WX := WC) (WY := WD) g' (fun _ h ↦ h) Q ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WC) g hg Q := by
    apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
    simp only [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι]
    rw [← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι i' (fun _ h ↦ h) Q,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι g' (fun _ h ↦ h) Q,
      Category.assoc, Category.assoc, internalHomPrecomp_comp, internalHomPrecomp_comp, hpo.w]
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  -- Uncurry `s.fst` and `s.snd` to glue on the pushout `D ⊗ s.pt`.
  let T := s.pt
  let uB : B ⊗ T ⟶ Q.obj :=
    MonoidalClosed.uncurry (s.fst ≫ (relativeInternalHom WB Q.obj).ι)
  let uC : C ⊗ T ⟶ Q.obj :=
    MonoidalClosed.uncurry (s.snd ≫ (relativeInternalHom WC Q.obj).ι)
  have hpoT : IsPushout (f ▷ T) (g ▷ T) (i' ▷ T) (g' ▷ T) :=
    hpo.map (MonoidalCategory.tensorRight T)
  have hu_eq : (f ▷ T) ≫ uB = (g ▷ T) ≫ uC := by
    dsimp only [uB, uC]
    rw [← MonoidalClosed.uncurry_pre_app, ← MonoidalClosed.uncurry_pre_app]
    congr 1
    change (s.fst ≫ (relativeInternalHom WB Q.obj).ι) ≫ internalHomPrecomp f Q.obj =
      (s.snd ≫ (relativeInternalHom WC Q.obj).ι) ≫ internalHomPrecomp g Q.obj
    rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι f hf Q,
      Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι g hg Q,
      ← Category.assoc, ← Category.assoc, s.condition]
  let uD : D ⊗ T ⟶ Q.obj := hpoT.desc uB uC hu_eq
  let lAmb : T ⟶ (ihom D).obj Q.obj := MonoidalClosed.curry uD
  have hlB : lAmb ≫ internalHomPrecomp i' Q.obj = s.fst ≫ (relativeInternalHom WB Q.obj).ι := by
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (lAmb ≫ (MonoidalClosed.pre i').app Q.obj) = uB
    rw [MonoidalClosed.uncurry_pre_app]
    dsimp only [lAmb]
    rw [MonoidalClosed.uncurry_curry]
    exact hpoT.inl_desc uB uC hu_eq
  have hlC : lAmb ≫ internalHomPrecomp g' Q.obj = s.snd ≫ (relativeInternalHom WC Q.obj).ι := by
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (lAmb ≫ (MonoidalClosed.pre g').app Q.obj) = uC
    rw [MonoidalClosed.uncurry_pre_app]
    dsimp only [lAmb]
    rw [MonoidalClosed.uncurry_curry]
    exact hpoT.inr_desc uB uC hu_eq
  -- Joint surjectivity of `(i', g')` on `D _⦋1⦌` shows `lAmb` lands in `relativeInternalHom WD Q.obj`.
  have hsurj1 : ∀ e : D _⦋1⦌,
      (∃ eB : B _⦋1⦌, i'.app (op ⦋1⦌) eB = e) ∨ (∃ eC : C _⦋1⦌, g'.app (op ⦋1⦌) eC = e) := by
    have hpo1 : IsPushout (f.app (op ⦋1⦌)) (g.app (op ⦋1⦌))
        (i'.app (op ⦋1⦌)) (g'.app (op ⦋1⦌)) :=
      hpo.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋1⦌))
    intro e
    rcases Types.jointly_surjective_of_isColimit hpo1.isColimit e with ⟨j, y, hy⟩
    rcases j with _ | _ | _
    · exact Or.inl ⟨f.app (op ⦋1⦌) y, by
        exact hy⟩
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
  let lRel : T ⟶ (relativeInternalHom WD Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift lAmb (by
      rintro U _ ⟨t, rfl⟩ j
      rw [← NatTrans.naturality_apply lAmb (SimplexCategory.const ⦋0⦌ U.unop j).op t]
      let t0 : T _⦋0⦌ := T.map (SimplexCategory.const ⦋0⦌ U.unop j).op t
      have hconst0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
        ext a; fin_cases a; rfl
      intro e he
      rcases hsurj1 e with ⟨eB, rfl⟩ | ⟨eC, rfl⟩
      · have hB := (s.fst.app (op ⦋0⦌) t0).property 0 eB he
        change EdgeIsEquivalence ((SSet.Edge.mk' eB).map (internalHomVertexMap B Q.obj
          (((ihom B).obj Q.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
            (s.fst.app (op ⦋0⦌) t0).val))) at hB
        rw [hconst0, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hB
        have heq : internalHomVertexMap B Q.obj ((s.fst.app (op ⦋0⦌) t0).val) =
            i' ≫ internalHomVertexMap D Q.obj (lAmb.app (op ⦋0⦌) t0) := by
          rw [← internalHomVertexMap_precomp]
          congr 1
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hlB (op ⦋0⦌)) t0).symm
        rw [heq] at hB
        let F := internalHomVertexMap D Q.obj (lAmb.app (op ⦋0⦌) t0)
        have hB0 : (i' ≫ F).app (op ⦋0⦌) (B.δ 1 eB) = F.app (op ⦋0⦌) (D.δ 1 (i'.app (op ⦋1⦌) eB)) :=
          congrArg (F.app (op ⦋0⦌))
            (NatTrans.naturality_apply i' (SimplexCategory.δ (1 : Fin 2)).op eB)
        have hB1 : (i' ≫ F).app (op ⦋0⦌) (B.δ 0 eB) = F.app (op ⦋0⦌) (D.δ 0 (i'.app (op ⦋1⦌) eB)) :=
          congrArg (F.app (op ⦋0⦌))
            (NatTrans.naturality_apply i' (SimplexCategory.δ (0 : Fin 2)).op eB)
        have hEdge : (SSet.Edge.mk' eB).map (i' ≫ F) =
            SSet.Edge.castEndpoints hB0 hB1 ((SSet.Edge.mk' (i'.app (op ⦋1⦌) eB)).map F) := by
          apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
        rw [hEdge] at hB
        have hB' := hB.castEndpoints hB0.symm hB1.symm
        have hE : SSet.Edge.castEndpoints hB0.symm hB1.symm
            (SSet.Edge.castEndpoints hB0 hB1 ((SSet.Edge.mk' (i'.app (op ⦋1⦌) eB)).map F)) =
            (SSet.Edge.mk' (i'.app (op ⦋1⦌) eB)).map F := by
          apply SSet.Edge.ext; simp
        exact hE ▸ hB'
      · have hC := (s.snd.app (op ⦋0⦌) t0).property 0 eC he
        change EdgeIsEquivalence ((SSet.Edge.mk' eC).map (internalHomVertexMap C Q.obj
          (((ihom C).obj Q.obj).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
            (s.snd.app (op ⦋0⦌) t0).val))) at hC
        rw [hconst0, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hC
        have heq : internalHomVertexMap C Q.obj ((s.snd.app (op ⦋0⦌) t0).val) =
            g' ≫ internalHomVertexMap D Q.obj (lAmb.app (op ⦋0⦌) t0) := by
          rw [← internalHomVertexMap_precomp]
          congr 1
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app hlC (op ⦋0⦌)) t0).symm
        rw [heq] at hC
        let F := internalHomVertexMap D Q.obj (lAmb.app (op ⦋0⦌) t0)
        have hC0 : (g' ≫ F).app (op ⦋0⦌) (C.δ 1 eC) = F.app (op ⦋0⦌) (D.δ 1 (g'.app (op ⦋1⦌) eC)) :=
          congrArg (F.app (op ⦋0⦌))
            (NatTrans.naturality_apply g' (SimplexCategory.δ (1 : Fin 2)).op eC)
        have hC1 : (g' ≫ F).app (op ⦋0⦌) (C.δ 0 eC) = F.app (op ⦋0⦌) (D.δ 0 (g'.app (op ⦋1⦌) eC)) :=
          congrArg (F.app (op ⦋0⦌))
            (NatTrans.naturality_apply g' (SimplexCategory.δ (0 : Fin 2)).op eC)
        have hEdge : (SSet.Edge.mk' eC).map (g' ≫ F) =
            SSet.Edge.castEndpoints hC0 hC1 ((SSet.Edge.mk' (g'.app (op ⦋1⦌) eC)).map F) := by
          apply SSet.Edge.ext; rw [SSet.Edge.castEndpoints_edge]; rfl
        rw [hEdge] at hC
        have hC' := hC.castEndpoints hC0.symm hC1.symm
        have hE : SSet.Edge.castEndpoints hC0.symm hC1.symm
            (SSet.Edge.castEndpoints hC0 hC1 ((SSet.Edge.mk' (g'.app (op ⦋1⦌) eC)).map F)) =
            (SSet.Edge.mk' (g'.app (op ⦋1⦌) eC)).map F := by
          apply SSet.Edge.ext; simp
        exact hE ▸ hC')
  refine ⟨lRel, ?_, ?_, ?_⟩
  · apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
    change lRel ≫ relativeInternalHomPrecompOfMarking (WX := WB) (WY := WD) i' (fun _ h ↦ h) Q ≫
      (relativeInternalHom WB Q.obj).ι = s.fst ≫ (relativeInternalHom WB Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι i' (fun _ h ↦ h) Q, ← Category.assoc]
    rw [show lRel ≫ (relativeInternalHom WD Q.obj).ι = lAmb from SSet.Subcomplex.lift_ι lAmb _]
    exact hlB
  · apply (cancel_mono (relativeInternalHom WC Q.obj).ι).1
    change lRel ≫ relativeInternalHomPrecompOfMarking (WX := WC) (WY := WD) g' (fun _ h ↦ h) Q ≫
      (relativeInternalHom WC Q.obj).ι = s.snd ≫ (relativeInternalHom WC Q.obj).ι
    rw [relativeInternalHomPrecompOfMarking_comp_ι g' (fun _ h ↦ h) Q, ← Category.assoc]
    rw [show lRel ≫ (relativeInternalHom WD Q.obj).ι = lAmb from SSet.Subcomplex.lift_ι lAmb _]
    exact hlC
  · intro m hmB hmC
    apply (cancel_mono (relativeInternalHom WD Q.obj).ι).1
    rw [show lRel ≫ (relativeInternalHom WD Q.obj).ι = lAmb from SSet.Subcomplex.lift_ι lAmb _]
    apply MonoidalClosed.uncurry_injective
    dsimp only [lAmb]
    rw [MonoidalClosed.uncurry_curry]
    apply hpoT.hom_ext
    · rw [hpoT.inl_desc, ← MonoidalClosed.uncurry_pre_app]
      change MonoidalClosed.uncurry ((m ≫ (relativeInternalHom WD Q.obj).ι) ≫
        internalHomPrecomp i' Q.obj) = uB
      rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι (WX := WB) (WY := WD) i' (fun _ h ↦ h) Q,
        ← Category.assoc,
        show m ≫ relativeInternalHomPrecompOfMarking (WX := WB) (WY := WD) i' (fun _ h ↦ h) Q = s.fst from hmB]
    · rw [hpoT.inr_desc, ← MonoidalClosed.uncurry_pre_app]
      change MonoidalClosed.uncurry ((m ≫ (relativeInternalHom WD Q.obj).ι) ≫
        internalHomPrecomp g' Q.obj) = uC
      rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι (WX := WC) (WY := WD) g' (fun _ h ↦ h) Q,
        ← Category.assoc,
        show m ≫ relativeInternalHomPrecompOfMarking (WX := WC) (WY := WD) g' (fun _ h ↦ h) Q = s.snd from hmC]

/-- Pushout gluing for `W`-localization equivalences: a morphism of pushout squares in `SSet.{u}`
along monomorphisms `f : A ⟶ B` and `f' : A' ⟶ B'` whose three corner maps `(αA, αB, αC)`
induce bicategorical equivalences on `Fun_W(-, Q)` induces a bicategorical equivalence on the
pushout `αD : D ⟶ D'`. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isPushout
    {A B C D A' B' C' D' : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i' : B ⟶ D} {g' : C ⟶ D}
    {f' : A' ⟶ B'} {g₁' : A' ⟶ C'} {i'' : B' ⟶ D'} {g'' : C' ⟶ D'}
    [Mono f] [Mono f']
    (hpo : IsPushout f g i' g') (hpo' : IsPushout f' g₁' i'' g'')
    (WD : EdgeMarking D) (WD' : EdgeMarking D')
    (αA : A ⟶ A') (αB : B ⟶ B') (αC : C ⟶ C') (αD : D ⟶ D')
    (hAB : αA ≫ f' = f ≫ αB) (hAC : αA ≫ g₁' = g ≫ αC)
    (hBD : αB ≫ i'' = i' ≫ αD) (hCD : αC ≫ g'' = g' ≫ αD)
    (hαD : ∀ e : D _⦋1⦌, WD.marked e → WD'.marked (αD.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u})
    (hEqA : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WD (f ≫ i'))
        (WY := pullbackEdgeMarking WD' (f' ≫ i''))
        αA (fun e he ↦ by
          change WD'.marked ((αA ≫ f' ≫ i'').app (op ⦋1⦌) e)
          rw [← Category.assoc, hAB, Category.assoc, hBD, ← Category.assoc]
          exact hαD _ he) Q))
    (hEqB : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WD i')
        (WY := pullbackEdgeMarking WD' i'')
        αB (fun e he ↦ by
          change WD'.marked ((αB ≫ i'').app (op ⦋1⦌) e)
          rw [hBD]
          exact hαD _ he) Q))
    (hEqC : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WD g')
        (WY := pullbackEdgeMarking WD' g'')
        αC (fun e he ↦ by
          change WD'.marked ((αC ≫ g'').app (op ⦋1⦌) e)
          rw [hCD]
          exact hαD _ he) Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WD) (WY := WD') αD hαD Q) := by
  let _ : SSet.Quasicategory Q.obj := Q.property
  let WB := pullbackEdgeMarking WD i'
  let WC := pullbackEdgeMarking WD g'
  let WA := pullbackEdgeMarking WD (f ≫ i')
  let WB' := pullbackEdgeMarking WD' i''
  let WC' := pullbackEdgeMarking WD' g''
  let WA' := pullbackEdgeMarking WD' (f' ≫ i'')
  let _ : SSet.Quasicategory (relativeInternalHom WA Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WA
  let _ : SSet.Quasicategory (relativeInternalHom WB Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WB
  let _ : SSet.Quasicategory (relativeInternalHom WC Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WC
  let _ : SSet.Quasicategory (relativeInternalHom WD Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WD
  let _ : SSet.Quasicategory (relativeInternalHom WA' Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WA'
  let _ : SSet.Quasicategory (relativeInternalHom WB' Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WB'
  let _ : SSet.Quasicategory (relativeInternalHom WC' Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WC'
  let _ : SSet.Quasicategory (relativeInternalHom WD' Q.obj : SSet.{u}) :=
    relativeInternalHom_quasicategory_of_quasicategory WD'
  have hpb := (relativeInternalHom_isPullback_of_isPushout hpo WD Q).flip
  have hpb' := (relativeInternalHom_isPullback_of_isPushout hpo' WD' Q).flip
  have hq : QCatIsofibration
      (relativeInternalHomPrecompOfMarking (WX := WA) (WY := WB) f (fun _ h ↦ h) Q) :=
    qcatIsofibration_relativeInternalHomPrecomp_of_mono f (fun _ h ↦ h) Q
  have hq' : QCatIsofibration
      (relativeInternalHomPrecompOfMarking (WX := WA') (WY := WB') f' (fun _ h ↦ h) Q) :=
    qcatIsofibration_relativeInternalHomPrecomp_of_mono f' (fun _ h ↦ h) Q
  let hαA : ∀ e : A _⦋1⦌, WA.marked e → WA'.marked (αA.app (op ⦋1⦌) e) := fun e he ↦ by
    change WD'.marked ((αA ≫ f' ≫ i'').app (op ⦋1⦌) e)
    rw [← Category.assoc, hAB, Category.assoc, hBD, ← Category.assoc]
    exact hαD _ he
  let hαB : ∀ e : B _⦋1⦌, WB.marked e → WB'.marked (αB.app (op ⦋1⦌) e) := fun e he ↦ by
    change WD'.marked ((αB ≫ i'').app (op ⦋1⦌) e)
    rw [hBD]
    exact hαD _ he
  let hαC : ∀ e : C _⦋1⦌, WC.marked e → WC'.marked (αC.app (op ⦋1⦌) e) := fun e he ↦ by
    change WD'.marked ((αC ≫ g'').app (op ⦋1⦌) e)
    rw [hCD]
    exact hαD _ he
  let hg : ∀ e : A _⦋1⦌, WA.marked e → WC.marked (g.app (op ⦋1⦌) e) := fun e he ↦ by
    change WD.marked ((g ≫ g').app (op ⦋1⦌) e)
    rw [← hpo.w]; exact he
  let hg₁' : ∀ e : A' _⦋1⦌, WA'.marked e → WC'.marked (g₁'.app (op ⦋1⦌) e) := fun e he ↦ by
    change WD'.marked ((g₁' ≫ g'').app (op ⦋1⦌) e)
    rw [← hpo'.w]; exact he
  have hAg :
      relativeInternalHomPrecompOfMarking (WX := WC) (WY := WC') αC hαC Q ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WC) g hg Q =
      relativeInternalHomPrecompOfMarking (WX := WA') (WY := WC') g₁' hg₁' Q ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WA') αA hαA Q := by
    apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
    simp only [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι]
    rw [← Category.assoc _ (relativeInternalHom WC Q.obj).ι,
      relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc _ (relativeInternalHom WA' Q.obj).ι,
      relativeInternalHomPrecompOfMarking_comp_ι,
      Category.assoc, Category.assoc, internalHomPrecomp_comp, internalHomPrecomp_comp, hAC]
  have hBq :
      relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WB) f (fun _ h ↦ h) Q =
      relativeInternalHomPrecompOfMarking (WX := WA') (WY := WB') f' (fun _ h ↦ h) Q ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WA') αA hαA Q := by
    apply (cancel_mono (relativeInternalHom WA Q.obj).ι).1
    calc
      (relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q ≫
          relativeInternalHomPrecompOfMarking (WX := WA) (WY := WB) f (fun _ h ↦ h) Q) ≫
          (relativeInternalHom WA Q.obj).ι
          = relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q ≫
              ((relativeInternalHom WB Q.obj).ι ≫ internalHomPrecomp f Q.obj) := by
            rw [Category.assoc,
              relativeInternalHomPrecompOfMarking_comp_ι (WX := WA) (WY := WB) f (fun _ h ↦ h) Q]
      _ = ((relativeInternalHom WB' Q.obj).ι ≫ internalHomPrecomp αB Q.obj) ≫
            internalHomPrecomp f Q.obj := by
            rw [← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι]
      _ = (relativeInternalHom WB' Q.obj).ι ≫ internalHomPrecomp (f ≫ αB) Q.obj := by
            rw [Category.assoc, internalHomPrecomp_comp]
      _ = (relativeInternalHom WB' Q.obj).ι ≫ internalHomPrecomp (αA ≫ f') Q.obj := by
            rw [hAB]
      _ = ((relativeInternalHom WB' Q.obj).ι ≫ internalHomPrecomp f' Q.obj) ≫
            internalHomPrecomp αA Q.obj := by
            rw [← internalHomPrecomp_comp, Category.assoc]
      _ = (relativeInternalHomPrecompOfMarking (WX := WA') (WY := WB') f' (fun _ h ↦ h) Q ≫
            (relativeInternalHom WA' Q.obj).ι) ≫ internalHomPrecomp αA Q.obj := by
            rw [← relativeInternalHomPrecompOfMarking_comp_ι (WX := WA') (WY := WB') f' (fun _ h ↦ h) Q]
      _ = (relativeInternalHomPrecompOfMarking (WX := WA') (WY := WB') f' (fun _ h ↦ h) Q ≫
            relativeInternalHomPrecompOfMarking (WX := WA) (WY := WA') αA hαA Q) ≫
            (relativeInternalHom WA Q.obj).ι := by
            rw [Category.assoc, ← relativeInternalHomPrecompOfMarking_comp_ι, ← Category.assoc]
  have hres := isBicategoricalEquivalence_pullback_of_isofibrations
    hpb' hpb hq' hq
    (relativeInternalHomPrecompOfMarking (WX := WC) (WY := WC') αC hαC Q)
    (relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q)
    (relativeInternalHomPrecompOfMarking (WX := WA) (WY := WA') αA hαA Q)
    hAg hBq hEqC hEqB hEqA
  have hw :
      (relativeInternalHomPrecompOfMarking (WX := WC') (WY := WD') g'' (fun _ h ↦ h) Q ≫
          relativeInternalHomPrecompOfMarking (WX := WC) (WY := WC') αC hαC Q) ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WC) g hg Q =
      (relativeInternalHomPrecompOfMarking (WX := WB') (WY := WD') i'' (fun _ h ↦ h) Q ≫
          relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q) ≫
        relativeInternalHomPrecompOfMarking (WX := WA) (WY := WB) f (fun _ h ↦ h) Q := by
    rw [Category.assoc, hAg, Category.assoc, hBq, ← Category.assoc, ← Category.assoc, hpb'.w]
  have hlift_eq :
      hpb.lift
        (relativeInternalHomPrecompOfMarking (WX := WC') (WY := WD') g'' (fun _ h ↦ h) Q ≫
          relativeInternalHomPrecompOfMarking (WX := WC) (WY := WC') αC hαC Q)
        (relativeInternalHomPrecompOfMarking (WX := WB') (WY := WD') i'' (fun _ h ↦ h) Q ≫
          relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q) hw =
      relativeInternalHomPrecompOfMarking (WX := WD) (WY := WD') αD hαD Q := by
    apply hpb.hom_ext
    · rw [hpb.lift_fst]
      apply (cancel_mono (relativeInternalHom WC Q.obj).ι).1
      calc
        (relativeInternalHomPrecompOfMarking (WX := WC') (WY := WD') g'' (fun _ h ↦ h) Q ≫
            relativeInternalHomPrecompOfMarking (WX := WC) (WY := WC') αC hαC Q) ≫
            (relativeInternalHom WC Q.obj).ι
            = relativeInternalHomPrecompOfMarking (WX := WC') (WY := WD') g'' (fun _ h ↦ h) Q ≫
                ((relativeInternalHom WC' Q.obj).ι ≫ internalHomPrecomp αC Q.obj) := by
              rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι]
        _ = ((relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp g'' Q.obj) ≫
              internalHomPrecomp αC Q.obj := by
              rw [← Category.assoc,
                relativeInternalHomPrecompOfMarking_comp_ι (WX := WC') (WY := WD') g'' (fun _ h ↦ h) Q]
        _ = (relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp (αC ≫ g'') Q.obj := by
              rw [Category.assoc, internalHomPrecomp_comp]
        _ = (relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp (g' ≫ αD) Q.obj := by
              rw [hCD]
        _ = ((relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp αD Q.obj) ≫
              internalHomPrecomp g' Q.obj := by
              rw [← internalHomPrecomp_comp, Category.assoc]
        _ = (relativeInternalHomPrecompOfMarking (WX := WD) (WY := WD') αD hαD Q ≫
              (relativeInternalHom WD Q.obj).ι) ≫ internalHomPrecomp g' Q.obj := by
              rw [← relativeInternalHomPrecompOfMarking_comp_ι]
        _ = (relativeInternalHomPrecompOfMarking (WX := WD) (WY := WD') αD hαD Q ≫
              relativeInternalHomPrecompOfMarking (WX := WC) (WY := WD) g' (fun _ h ↦ h) Q) ≫
              (relativeInternalHom WC Q.obj).ι := by
              rw [Category.assoc,
                ← relativeInternalHomPrecompOfMarking_comp_ι (WX := WC) (WY := WD) g' (fun _ h ↦ h) Q,
                ← Category.assoc]
    · rw [hpb.lift_snd]
      apply (cancel_mono (relativeInternalHom WB Q.obj).ι).1
      calc
        (relativeInternalHomPrecompOfMarking (WX := WB') (WY := WD') i'' (fun _ h ↦ h) Q ≫
            relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q) ≫
            (relativeInternalHom WB Q.obj).ι
            = relativeInternalHomPrecompOfMarking (WX := WB') (WY := WD') i'' (fun _ h ↦ h) Q ≫
                ((relativeInternalHom WB' Q.obj).ι ≫ internalHomPrecomp αB Q.obj) := by
              rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι]
        _ = ((relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp i'' Q.obj) ≫
              internalHomPrecomp αB Q.obj := by
              rw [← Category.assoc,
                relativeInternalHomPrecompOfMarking_comp_ι (WX := WB') (WY := WD') i'' (fun _ h ↦ h) Q]
        _ = (relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp (αB ≫ i'') Q.obj := by
              rw [Category.assoc, internalHomPrecomp_comp]
        _ = (relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp (i' ≫ αD) Q.obj := by
              rw [hBD]
        _ = ((relativeInternalHom WD' Q.obj).ι ≫ internalHomPrecomp αD Q.obj) ≫
              internalHomPrecomp i' Q.obj := by
              rw [← internalHomPrecomp_comp, Category.assoc]
        _ = (relativeInternalHomPrecompOfMarking (WX := WD) (WY := WD') αD hαD Q ≫
              (relativeInternalHom WD Q.obj).ι) ≫ internalHomPrecomp i' Q.obj := by
              rw [← relativeInternalHomPrecompOfMarking_comp_ι]
        _ = (relativeInternalHomPrecompOfMarking (WX := WD) (WY := WD') αD hαD Q ≫
              relativeInternalHomPrecompOfMarking (WX := WB) (WY := WD) i' (fun _ h ↦ h) Q) ≫
              (relativeInternalHom WB Q.obj).ι := by
              rw [Category.assoc,
                ← relativeInternalHomPrecompOfMarking_comp_ι (WX := WB) (WY := WD) i' (fun _ h ↦ h) Q,
                ← Category.assoc]
  have hQCatEq :
      (ObjectProperty.homMk
        (hpb.lift
          (relativeInternalHomPrecompOfMarking (WX := WC') (WY := WD') g'' (fun _ h ↦ h) Q ≫
            relativeInternalHomPrecompOfMarking (WX := WC) (WY := WC') αC hαC Q)
          (relativeInternalHomPrecompOfMarking (WX := WB') (WY := WD') i'' (fun _ h ↦ h) Q ≫
            relativeInternalHomPrecompOfMarking (WX := WB) (WY := WB') αB hαB Q) hw) :
        relativeInternalHomQCat WD' Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory D' Q.obj Q.property WD') ⟶
          relativeInternalHomQCat WD Q.obj
            (@relativeInternalHom_quasicategory_of_quasicategory D Q.obj Q.property WD)) =
      relativeInternalHomPrecompQCatOfMarking (WX := WD) (WY := WD') αD hαD Q := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact hlift_eq
  exact hQCatEq ▸ hres

end MarkedLocalizationIsofibrationAndPushout

/-! ## Section 3: Simplex contractibility and bisimplicial diagonal localization -/

section SimplexContractibilityAndBisimplicialDiagonal

/-- Any `1`-morphism `2`-isomorphic to a bicategorical equivalence in `SSet.QCat` is itself a
bicategorical equivalence. -/
theorem isBicategoricalEquivalence_of_twoIso {A B : SSet.QCat.{u}} {f g : A ⟶ B}
    (α : let _ : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B; f ≅ g)
    (hf : IsBicategoricalEquivalence f) :
    IsBicategoricalEquivalence g := by
  let _ : Category (A ⟶ B) := SSet.QCat.bicategory.homCategory A B
  let _ : Category (A ⟶ A) := SSet.QCat.bicategory.homCategory A A
  let _ : Category (B ⟶ B) := SSet.QCat.bicategory.homCategory B B
  obtain ⟨e, rfl⟩ := hf
  let unit : 𝟙 A ≅ g ≫ e.inv :=
    e.unit ≪≫ Bicategory.whiskerRightIso α e.inv
  let counit : e.inv ≫ g ≅ 𝟙 B :=
    Bicategory.whiskerLeftIso e.inv α.symm ≪≫ e.counit
  exact isBicategoricalEquivalence_of_twoIsos g e.inv unit counit

private lemma internalHomVertexMap_transpose_app_local
    {A B Q : SSet.{u}} (a : A ⟶ (ihom B).obj Q) (x : B _⦋0⦌) :
    internalHomVertexMap A Q ((transposeInternalHom a).app _ x) =
      a ≫ internalHomEvaluationAtVertex B Q x := by
  apply MonoidalClosed.curry'_injective
  rw [internalHomVertexMap, MonoidalClosed.curry'_uncurry']
  rw [parameterizedUnitHomEquiv_symm_natural]
  apply MonoidalClosed.uncurry_injective
  unfold transposeInternalHom internalHomEvaluationAtVertex MonoidalClosed.curry'
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq]
  rw [BraidedCategory.braiding_naturality_right_assoc]
  ext U z
  rfl

private lemma edgeIsEquivalence_map_comp_of_mk'_local {X Y Z : SSet.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (e : X _⦋1⦌)
    (h : EdgeIsEquivalence ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g)) :
    EdgeIsEquivalence ((SSet.Edge.mk' e).map (f ≫ g)) := by
  have heq : SSet.Edge.castEndpoints
      (by change g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (X.δ (1 : Fin 2) e)) =
            g.app (op ⦋0⦌) (Y.δ (1 : Fin 2) (f.app (op ⦋1⦌) e))
          exact congrArg (g.app (op ⦋0⦌))
            (NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op e))
      (by change g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (X.δ (0 : Fin 2) e)) =
            g.app (op ⦋0⦌) (Y.δ (0 : Fin 2) (f.app (op ⦋1⦌) e))
          exact congrArg (g.app (op ⦋0⦌))
            (NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op e))
      ((SSet.Edge.mk' (f.app (op ⦋1⦌) e)).map g) =
      (SSet.Edge.mk' e).map (f ≫ g) := by
    apply SSet.Edge.ext
    rw [SSet.Edge.castEndpoints_edge]
    rfl
  rw [← heq]
  exact h.castEndpoints _ _

/-- General pointwise equivalence criterion for `ihom K Q.obj`: works for ANY simplicial set `K`
(not necessarily a quasicategory) and any quasicategory `Q`. -/
theorem internalHomPointwiseEquivalence_general
    {K : SSet.{u}} {Q : SSet.QCat.{u}}
    {x y : ((ihom K).obj Q.obj) _⦋0⦌}
    (e : SSet.Edge x y)
    (he : ∀ k : K _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk'
        (SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm e.edge ≫ internalHomEvaluationAtVertex K Q.obj k)))) :
    EdgeIsEquivalence e := by
  let _ : SSet.Quasicategory Q.obj := Q.property
  let a : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q.obj := SSet.yonedaEquiv.symm e.edge
  let aT : K ⟶ (ihom (Δ[1] : SSet.{u})).obj Q.obj := transposeInternalHom a
  have haT_vertex : ∀ k : K _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
        (internalHomVertexMap (Δ[1] : SSet.{u}) Q.obj (aT.app (op ⦋0⦌) k)))) := by
    intro k
    rw [internalHomVertexMap_transpose_app_local]
    exact he k
  let eFamily : K ⟶ (equivalenceEdgeInternalHom Q.obj : SSet.{u}) :=
    SSet.Subcomplex.lift aT (by
      rintro U _ ⟨s, rfl⟩ i
      rw [← NatTrans.naturality_apply aT (SimplexCategory.const ⦋0⦌ U.unop i).op s]
      exact haT_vertex _)
  let p := equivalenceIntervalRestrictionToEquivalenceEdges Q.obj
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p :=
    intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers
      Q.obj (hasAllSpecialLeftHornFillers_direct Q.obj)
  let sectionMap : (equivalenceEdgeInternalHom Q.obj : SSet.{u}) ⟶
      (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q.obj :=
    sectionOfMonoRLP p hp
  let F : K ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q.obj :=
    eFamily ≫ sectionMap
  have hFpre : F ≫ internalHomPrecomp equivalenceIntervalInclusion Q.obj = aT := by
    calc
      _ = eFamily ≫ (sectionMap ≫ p) ≫ (equivalenceEdgeInternalHom Q.obj).ι := by
        dsimp only [F, p]
        simp only [Category.assoc]
        rw [equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion]
      _ = eFamily ≫ (equivalenceEdgeInternalHom Q.obj).ι := by
        rw [sectionOfMonoRLP_comp]
        simp
      _ = aT := SSet.Subcomplex.lift_ι _ _
  let FT : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ (ihom K).obj Q.obj :=
    transposeInternalHom F
  have hFTrestrict : equivalenceIntervalInclusion ≫ FT = a := by
    calc
      _ = transposeInternalHom (F ≫ internalHomPrecomp equivalenceIntervalInclusion Q.obj) :=
        transposeInternalHom_pre equivalenceIntervalInclusion F
      _ = transposeInternalHom aT := congrArg transposeInternalHom hFpre
      _ = a := transposeInternalHom_transpose a
  have hrestriction : equivalenceIntervalRestriction FT = e.edge := by
    have h := congrArg SSet.yonedaEquiv hFTrestrict
    simp only [equivalenceIntervalInclusion, SSet.yonedaEquiv_comp, a,
      Equiv.apply_symm_apply] at h
    exact h
  have he' : EdgeIsEquivalence (SSet.Edge.mk' e.edge) := by
    rw [← hrestriction]
    exact equivalenceIntervalRestriction_isEquivalence FT
  let ec := SSet.Edge.castEndpoints e.src_eq.symm e.tgt_eq.symm (SSet.Edge.mk' e.edge)
  have hec : ec = e := by
    apply SSet.Edge.ext
    simp only [ec, SSet.Edge.castEndpoints_edge, SSet.Edge.mk'_edge]
  rw [← hec]
  exact he'.castEndpoints e.src_eq.symm e.tgt_eq.symm

/-- General marked simplicial homotopy lemma (without requiring `[SSet.Quasicategory X]`):
given a simplicial homotopy `H : Δ[1] ⊗ X ⟶ Y` from `f` to `g` whose vertex tracks are marked
in `WY`, precomposition along `f` and `g` are `2`-isomorphic on `relativeInternalHomQCat`. -/
noncomputable def relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
    {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    {f g : X ⟶ Y}
    (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (hg : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (g.app (op ⦋1⦌) e))
    (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ Y)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ H = f)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = g)
    (hmark : ∀ x : X _⦋0⦌,
      WY.marked (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ X).obj (op ⦋1⦌))))
    (Q : SSet.QCat.{u}) :
    let _ : Category
      (relativeInternalHomQCat WY Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY) ⟶
        relativeInternalHomQCat WX Q.obj
          (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX)) :=
      SSet.QCat.bicategory.homCategory _ _
    relativeInternalHomPrecompQCatOfMarking f hf Q ≅
      relativeInternalHomPrecompQCatOfMarking g hg Q := by
  let _ : SSet.Quasicategory Q.obj := Q.property
  let _ : SSet.Quasicategory ((ihom X).obj Q.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom Y).obj Q.obj) := quasicategory_ihom
  let FY : SSet.QCat.{u} :=
    relativeInternalHomQCat WY Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY)
  let FX : SSet.QCat.{u} :=
    relativeInternalHomQCat WX Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory X Q.obj Q.property WX)
  let uncurryHraw : ((Δ[1] : SSet.{u}) ⊗ FY.obj) ⊗ X ⟶ Q.obj :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ FY.obj) X ≫
          CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) FY.obj)
        (CartesianMonoidalCategory.snd ((Δ[1] : SSet.{u}) ⊗ FY.obj) X) ≫ H)
      (CartesianMonoidalCategory.fst ((Δ[1] : SSet.{u}) ⊗ FY.obj) X ≫
        CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) FY.obj ≫
        (relativeInternalHom WY Q.obj).ι)
      ≫ (ihom.ev Y).app Q.obj
  let Hraw : (Δ[1] : SSet.{u}) ⊗ FY.obj ⟶ (ihom X).obj Q.obj :=
    MonoidalClosed.curry ((β_ X ((Δ[1] : SSet.{u}) ⊗ FY.obj)).hom ≫ uncurryHraw)
  have hHraw_vertex : ∀ (U : SimplexCategoryᵒᵖ) (p : ((Δ[1] : SSet.{u}) ⊗ FY.obj).obj U)
      (i : Fin (U.unop.len + 1)),
      internalHomVertexMap X Q.obj
        (((ihom X).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op (Hraw.app U p)) =
      (if SSet.stdSimplex.asOrderHom p.1 i = 0 then f else g) ≫
        internalHomVertexMap Y Q.obj
          (((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2.val) := by
    intro U p i
    rw [← NatTrans.naturality_apply Hraw (SimplexCategory.const ⦋0⦌ U.unop i).op p]
    let t0 : (Δ[1] : SSet.{u}) _⦋0⦌ :=
      (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.1
    let s0 : FY.obj _⦋0⦌ :=
      FY.obj.map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2
    have ht0 : SSet.stdSimplex.asOrderHom t0 0 = SSet.stdSimplex.asOrderHom p.1 i := rfl
    apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro x
    change ((ihom.ev Y).app Q.obj).app V
        (H.app V ((Δ[1] : SSet.{u}).map (SimplexCategory.const V.unop ⦋0⦌ 0).op t0, x),
         ((ihom Y).obj Q.obj).map (SimplexCategory.const V.unop ⦋0⦌ 0).op s0.val) = _
    by_cases hi : SSet.stdSimplex.asOrderHom p.1 i = 0
    · simp only [hi, ↓reduceIte]
      have ht0_eq : t0 = stdSimplex1Vertex0 := by
        apply SSet.stdSimplex.ext; intro j
        rw [Fin.eq_zero j]
        change SSet.stdSimplex.asOrderHom t0 0 = 0
        rw [ht0, hi]
      rw [ht0_eq]
      have h0x : H.app V ((SSet.const stdSimplex1Vertex0).app V x, x) = f.app V x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h0 V) x
      change ((ihom.ev Y).app Q.obj).app V
          (H.app V ((SSet.const stdSimplex1Vertex0).app V x, x),
           ((ihom Y).obj Q.obj).map (SimplexCategory.const V.unop ⦋0⦌ 0).op s0.val) = _
      rw [h0x]; rfl
    · simp only [hi, ↓reduceIte]
      have ht0_eq : t0 = stdSimplex1Vertex1 := by
        apply SSet.stdSimplex.ext; intro j
        rw [Fin.eq_zero j]
        change SSet.stdSimplex.asOrderHom t0 0 = 1
        rw [ht0]
        generalize hval : SSet.stdSimplex.asOrderHom p.1 i = a at hi ⊢
        fin_cases a
        · exact absurd rfl hi
        · rfl
      rw [ht0_eq]
      have h1x : H.app V ((SSet.const stdSimplex1Vertex1).app V x, x) = g.app V x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app h1 V) x
      change ((ihom.ev Y).app Q.obj).app V
          (H.app V ((SSet.const stdSimplex1Vertex1).app V x, x),
           ((ihom Y).obj Q.obj).map (SimplexCategory.const V.unop ⦋0⦌ 0).op s0.val) = _
      rw [h1x]; rfl
  let Hlift : (Δ[1] : SSet.{u}) ⊗ FY.obj ⟶ FX.obj :=
    SSet.Subcomplex.lift Hraw (by
      rintro U _ ⟨p, rfl⟩ i
      rw [hHraw_vertex U p i]
      intro e he
      have hs : InvertsMarkedEdges WY
          (internalHomVertexMap Y Q.obj
            (((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋0⦌ U.unop i).op p.2.val)) :=
        p.2.property i
      by_cases hi : SSet.stdSimplex.asOrderHom p.1 i = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
        exact edgeIsEquivalence_map_comp_of_mk'_local f _ e (hs (f.app (op ⦋1⦌) e) (hf e he))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
        exact edgeIsEquivalence_map_comp_of_mk'_local g _ e (hs (g.app (op ⦋1⦌) e) (hg e he)))
  have hHraw0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 FY.obj) ≫ Hraw =
      (relativeInternalHom WY Q.obj).ι ≫ internalHomPrecomp f Q.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [Hraw]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h0x : H.app U ((SSet.const stdSimplex1Vertex0).app U p.1, p.1) = f.app U p.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h0 U) p.1
    change ((ihom.ev Y).app Q.obj).app U
        (H.app U ((SSet.const stdSimplex1Vertex0).app U p.1, p.1), p.2.val) =
      ((ihom.ev Y).app Q.obj).app U (f.app U p.1, p.2.val)
    rw [h0x]
  have hHlift0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 FY.obj) ≫
      Hlift = (relativeInternalHomPrecompQCatOfMarking f hf Q).hom := by
    apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
    exact
      (show (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 FY.obj) ≫ Hlift) ≫
          (relativeInternalHom WX Q.obj).ι =
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 FY.obj) ≫ Hraw by
        ext U s; rfl).trans
      (hHraw0.trans (relativeInternalHomPrecompOfMarking_comp_ι f hf Q).symm)
  have hHraw1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 FY.obj) ≫ Hraw =
      (relativeInternalHom WY Q.obj).ι ≫ internalHomPrecomp g Q.obj := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left]
    dsimp only [Hraw]
    rw [MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
    have h1x : H.app U ((SSet.const stdSimplex1Vertex1).app U p.1, p.1) = g.app U p.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h1 U) p.1
    change ((ihom.ev Y).app Q.obj).app U
        (H.app U ((SSet.const stdSimplex1Vertex1).app U p.1, p.1), p.2.val) =
      ((ihom.ev Y).app Q.obj).app U (g.app U p.1, p.2.val)
    rw [h1x]
  have hHlift1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 FY.obj) ≫
      Hlift = (relativeInternalHomPrecompQCatOfMarking g hg Q).hom := by
    apply (cancel_mono (relativeInternalHom WX Q.obj).ι).1
    exact
      (show (CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 FY.obj) ≫ Hlift) ≫
          (relativeInternalHom WX Q.obj).ι =
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 FY.obj) ≫ Hraw by
        ext U s; rfl).trans
      (hHraw1.trans (relativeInternalHomPrecompOfMarking_comp_ι g hg Q).symm)
  refine homotopyToTwoIso Hlift hHlift0 hHlift1 fun F ↦ ?_
  let eFX : SSet.Edge (X := (relativeInternalHom WX Q.obj : SSet.{u})) _ _ :=
    SSet.Edge.mk' (Hlift.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F) :
        ((Δ[1] : SSet.{u}) ⊗ FY.obj) _⦋1⦌))
  refine (fullSubcomplexOnVertices_edgeIsEquivalence_iff
    (X := (ihom X).obj Q.obj)
    (P := fun v ↦ InvertsMarkedEdges WX (internalHomVertexMap X Q.obj v)) eFX).2 ?_
  let eAmb := eFX.map (relativeInternalHom WX Q.obj).ι
  let Fmap : Y ⟶ Q.obj := internalHomVertexMap Y Q.obj F.val
  have hFmap : InvertsMarkedEdges WY Fmap :=
    (mem_relativeInternalHom_zero_iff WY Q.obj F.val).1 F.property
  change EdgeIsEquivalence eAmb
  refine internalHomPointwiseEquivalence_general eAmb fun x ↦ ?_
  let ex : Y _⦋1⦌ :=
    H.app (op ⦋1⦌)
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
        ((Δ[1] : SSet.{u}) ⊗ X).obj (op ⦋1⦌))
  have hinv := hFmap ex (hmark x)
  have hedge :
      SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm eAmb.edge ≫ internalHomEvaluationAtVertex X Q.obj x) =
      ((SSet.Edge.mk' ex).map Fmap).edge := by
    have hun_nat : MonoidalClosed.uncurry Hraw =
        (β_ X ((Δ[1] : SSet.{u}) ⊗ FY.obj)).hom ≫ uncurryHraw :=
      MonoidalClosed.uncurry_curry _
    have hun := ConcreteCategory.congr_hom (NatTrans.congr_app hun_nat (op ⦋1⦌))
      ((X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
         FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F)) :
        (X ⊗ ((Δ[1] : SSet.{u}) ⊗ FY.obj)).obj (op ⦋1⦌))
    change ((ihom.ev X).app Q.obj).app (op ⦋1⦌)
        (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x,
         Hraw.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
           FY.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F)) =
      ((ihom.ev Y).app Q.obj).app (op ⦋1⦌)
        (ex, ((ihom Y).obj Q.obj).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op F.val)
    exact hun
  have hcast_x :
      SSet.Edge.castEndpoints
        (by rw [← (SSet.Edge.mk' (SSet.yonedaEquiv
              (SSet.yonedaEquiv.symm eAmb.edge ≫ internalHomEvaluationAtVertex X Q.obj x))).src_eq,
              hedge]
            exact ((SSet.Edge.mk' ex).map Fmap).src_eq)
        (by rw [← (SSet.Edge.mk' (SSet.yonedaEquiv
              (SSet.yonedaEquiv.symm eAmb.edge ≫ internalHomEvaluationAtVertex X Q.obj x))).tgt_eq,
              hedge]
            exact ((SSet.Edge.mk' ex).map Fmap).tgt_eq)
        ((SSet.Edge.mk' ex).map Fmap) =
      SSet.Edge.mk' (SSet.yonedaEquiv
        (SSet.yonedaEquiv.symm eAmb.edge ≫ internalHomEvaluationAtVertex X Q.obj x)) := by
    apply SSet.Edge.ext
    rw [SSet.Edge.castEndpoints_edge]
    exact hedge.symm
  rw [← hcast_x]
  exact hinv.castEndpoints _ _

/-- The initial vertex `0` of the standard `n`-simplex `Δ[n]`. -/
def stdSimplexVertex0 (n : ℕ) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)

/-- The canonical contracting homotopy `Δ[1] ⊗ Δ[n] ⟶ Δ[n]` from the constant map at vertex `0`
to `𝟙 Δ[n]`. -/
def stdSimplexZeroConeHomotopy (n : ℕ) :
    (Δ[1] : SSet.{u}) ⊗ (Δ[n] : SSet.{u}) ⟶ (Δ[n] : SSet.{u}) where
  app U := TypeCat.ofHom fun p ↦
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        { toFun := fun i ↦
            if SSet.stdSimplex.asOrderHom p.1 i = 0 then (0 : Fin (n + 1))
            else SSet.stdSimplex.asOrderHom p.2 i
          monotone' := fun i j hij ↦ by
            by_cases hi : SSet.stdSimplex.asOrderHom p.1 i = 0
            · simp only [hi, ↓reduceIte]
              exact Fin.zero_le _
            · simp only [hi, ↓reduceIte]
              have hj : SSet.stdSimplex.asOrderHom p.1 j ≠ 0 := by
                have hle : SSet.stdSimplex.asOrderHom p.1 i ≤ SSet.stdSimplex.asOrderHom p.1 j :=
                  (SSet.stdSimplex.asOrderHom p.1).monotone hij
                intro h0
                rw [h0] at hle
                exact hi (le_antisymm hle (Fin.zero_le _))
              simp only [hj, ↓reduceIte]
              exact (SSet.stdSimplex.asOrderHom p.2).monotone hij })
  naturality {U V} f := by
    apply ConcreteCategory.hom_ext; intro p
    apply SSet.stdSimplex.ext; intro i
    rfl

lemma stdSimplexZeroConeHomotopy_zero (n : ℕ) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 (Δ[n] : SSet.{u})) ≫
      stdSimplexZeroConeHomotopy n =
    SSet.const (stdSimplexVertex0 n) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
  apply SSet.stdSimplex.ext; intro i
  rfl

lemma stdSimplexZeroConeHomotopy_one (n : ℕ) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[n] : SSet.{u})) ≫
      stdSimplexZeroConeHomotopy n =
    𝟙 (Δ[n] : SSet.{u}) := by
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro σ
  apply SSet.stdSimplex.ext; intro i
  rfl

/-- For any `n : ℕ` and marked simplicial set `(Y, WY)`, the projection `Δ[n] ⊗ Y ⟶ Y`
(with the pulled-back marking on `Δ[n] ⊗ Y`) induces a bicategorical equivalence on
`relativeInternalHomQCat - Q`. -/
theorem prodStdSimplexProj_isWLocalizationEquivalence
    (n : ℕ) {Y : SSet.{u}} (WY : EdgeMarking Y) (Q : SSet.QCat.{u}) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WY (CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) Y))
        (WY := WY)
        (CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) Y)
        (fun _ h ↦ h) Q) := by
  let π : (Δ[n] : SSet.{u}) ⊗ Y ⟶ Y := CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) Y
  let ι : Y ⟶ (Δ[n] : SSet.{u}) ⊗ Y :=
    CartesianMonoidalCategory.lift (SSet.const (stdSimplexVertex0 n)) (𝟙 Y)
  let Wprod : EdgeMarking ((Δ[n] : SSet.{u}) ⊗ Y) := pullbackEdgeMarking WY π
  have hιπ : ι ≫ π = 𝟙 Y := CartesianMonoidalCategory.lift_snd _ _
  have hι_mark : ∀ e : Y _⦋1⦌, WY.marked e → Wprod.marked (ι.app (op ⦋1⦌) e) := by
    intro e he
    change WY.marked ((ι ≫ π).app (op ⦋1⦌) e)
    rw [hιπ]
    exact he
  let Fπ := relativeInternalHomPrecompQCatOfMarking (WX := Wprod) (WY := WY) π (fun _ h ↦ h) Q
  let Fι := relativeInternalHomPrecompQCatOfMarking (WX := WY) (WY := Wprod) ι hι_mark Q
  let FY : SSet.QCat.{u} :=
    relativeInternalHomQCat WY Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory Y Q.obj Q.property WY)
  let Fprod : SSet.QCat.{u} :=
    relativeInternalHomQCat Wprod Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory ((Δ[n] : SSet.{u}) ⊗ Y) Q.obj Q.property Wprod)
  let _ : Category (FY ⟶ FY) := SSet.QCat.bicategory.homCategory FY FY
  let _ : Category (Fprod ⟶ Fprod) := SSet.QCat.bicategory.homCategory Fprod Fprod
  have hFπFι : Fπ ≫ Fι = 𝟙 _ := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WY Q.obj).ι).1
    have hπm : ∀ e : ((Δ[n] : SSet.{u}) ⊗ Y) _⦋1⦌,
        Wprod.marked e → WY.marked (π.app (op ⦋1⦌) e) := fun _ h ↦ h
    change (relativeInternalHomPrecompOfMarking (WX := Wprod) (WY := WY) π hπm Q ≫
        relativeInternalHomPrecompOfMarking (WX := WY) (WY := Wprod) ι hι_mark Q) ≫
        (relativeInternalHom WY Q.obj).ι =
      𝟙 (relativeInternalHom WY Q.obj : SSet.{u}) ≫ (relativeInternalHom WY Q.obj).ι
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
      Category.assoc, internalHomPrecomp_comp, hιπ]
    simp [internalHomPrecomp]
  let H : (Δ[1] : SSet.{u}) ⊗ ((Δ[n] : SSet.{u}) ⊗ Y) ⟶ (Δ[n] : SSet.{u}) ⊗ Y :=
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) ((Δ[n] : SSet.{u}) ⊗ Y))
        (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((Δ[n] : SSet.{u}) ⊗ Y) ≫
          CartesianMonoidalCategory.fst (Δ[n] : SSet.{u}) Y) ≫
        stdSimplexZeroConeHomotopy n)
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ((Δ[n] : SSet.{u}) ⊗ Y) ≫ π)
  have hH0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
      (𝟙 ((Δ[n] : SSet.{u}) ⊗ Y)) ≫ H = π ≫ ι := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.assoc,
        CartesianMonoidalCategory.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      apply SSet.stdSimplex.ext; intro i
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.lift_snd]
      simp [π]
  have hH1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
      (𝟙 ((Δ[n] : SSet.{u}) ⊗ Y)) ≫ H = 𝟙 ((Δ[n] : SSet.{u}) ⊗ Y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      apply SSet.stdSimplex.ext; intro i
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      simp [π]
  have hHmark : ∀ x : ((Δ[n] : SSet.{u}) ⊗ Y) _⦋0⦌,
      Wprod.marked (H.app (op ⦋1⦌)
        ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          ((Δ[n] : SSet.{u}) ⊗ Y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) :
          ((Δ[1] : SSet.{u}) ⊗ ((Δ[n] : SSet.{u}) ⊗ Y)).obj (op ⦋1⦌))) := by
    intro x
    change WY.marked (Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x.2)
    have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; simp
    rw [hconst]
    exact WY.id_marked x.2
  have hFιFπ_eq : Fι ≫ Fπ =
      relativeInternalHomPrecompQCatOfMarking (WX := Wprod) (WY := Wprod) (π ≫ ι)
        (fun e he ↦ hι_mark (π.app (op ⦋1⦌) e) he) Q :=
    relativeInternalHomPrecompQCatOfMarking_comp π (fun _ h ↦ h) ι hι_mark Q
  let counit : Fι ≫ Fπ ≅ 𝟙 _ :=
    eqToIso hFιFπ_eq ≪≫
      relativeInternalHomPrecomp_twoIso_of_markedHomotopy_general
        (WX := Wprod) (WY := Wprod)
        (f := π ≫ ι) (g := 𝟙 ((Δ[n] : SSet.{u}) ⊗ Y))
        (fun e he ↦ hι_mark (π.app (op ⦋1⦌) e) he) (fun _ h ↦ h)
        H hH0 hH1 hHmark Q ≪≫
      eqToIso (relativeInternalHomPrecompQCatOfMarking_id Wprod Q)
  let unit : 𝟙 _ ≅ Fπ ≫ Fι := (eqToIso hFπFι).symm
  exact isBicategoricalEquivalence_of_twoIsos Fπ Fι unit counit

/-- Taking the product with a standard simplex `Δ[n]` preserves `W`-localization equivalences
(with markings pulled back along the projections to `X` and `Y`). -/
theorem prodStdSimplexMap_isWLocalizationEquivalence
    (n : ℕ) {X Y : SSet.{u}} {WX : EdgeMarking X} {WY : EdgeMarking Y}
    (f : X ⟶ Y) (hf : ∀ e : X _⦋1⦌, WX.marked e → WY.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u})
    (hfEq : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) f hf Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := pullbackEdgeMarking WX (CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) X))
        (WY := pullbackEdgeMarking WY (CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) Y))
        (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ f)
        (fun _ he ↦ hf _ he) Q) := by
  let πX : (Δ[n] : SSet.{u}) ⊗ X ⟶ X := CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) X
  let πY : (Δ[n] : SSet.{u}) ⊗ Y ⟶ Y := CartesianMonoidalCategory.snd (Δ[n] : SSet.{u}) Y
  let WX' := pullbackEdgeMarking WX πX
  let WY' := pullbackEdgeMarking WY πY
  let FπX := relativeInternalHomPrecompQCatOfMarking (WX := WX') (WY := WX) πX (fun _ h ↦ h) Q
  let FπY := relativeInternalHomPrecompQCatOfMarking (WX := WY') (WY := WY) πY (fun _ h ↦ h) Q
  let Ff := relativeInternalHomPrecompQCatOfMarking (WX := WX) (WY := WY) f hf Q
  let Fprod := relativeInternalHomPrecompQCatOfMarking (WX := WX') (WY := WY')
    (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ f) (fun _ he ↦ hf _ he) Q
  have hπXEq : IsBicategoricalEquivalence FπX :=
    prodStdSimplexProj_isWLocalizationEquivalence n WX Q
  have hπYEq : IsBicategoricalEquivalence FπY :=
    prodStdSimplexProj_isWLocalizationEquivalence n WY Q
  have hsq : (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ f) ≫ πY = πX ≫ f := by
    simp [πX, πY]
  have hFsq : FπY ≫ Fprod = Ff ≫ FπX := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply (cancel_mono (relativeInternalHom WX' Q.obj).ι).1
    have hπXm : ∀ e : ((Δ[n] : SSet.{u}) ⊗ X) _⦋1⦌,
        WX'.marked e → WX.marked (πX.app (op ⦋1⦌) e) := fun _ h ↦ h
    have hπYm : ∀ e : ((Δ[n] : SSet.{u}) ⊗ Y) _⦋1⦌,
        WY'.marked e → WY.marked (πY.app (op ⦋1⦌) e) := fun _ h ↦ h
    have hpm : ∀ e : ((Δ[n] : SSet.{u}) ⊗ X) _⦋1⦌,
        WX'.marked e → WY'.marked ((𝟙 (Δ[n] : SSet.{u}) ⊗ₘ f).app (op ⦋1⦌) e) :=
      fun _ he ↦ hf _ he
    change (relativeInternalHomPrecompOfMarking (WX := WY') (WY := WY) πY hπYm Q ≫
        relativeInternalHomPrecompOfMarking (WX := WX') (WY := WY')
          (𝟙 (Δ[n] : SSet.{u}) ⊗ₘ f) hpm Q) ≫
        (relativeInternalHom WX' Q.obj).ι =
      (relativeInternalHomPrecompOfMarking (WX := WX) (WY := WY) f hf Q ≫
        relativeInternalHomPrecompOfMarking (WX := WX') (WY := WX) πX hπXm Q) ≫
        (relativeInternalHom WX' Q.obj).ι
    rw [Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
      Category.assoc, internalHomPrecomp_comp,
      Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
      ← Category.assoc, relativeInternalHomPrecompOfMarking_comp_ι,
      Category.assoc, internalHomPrecomp_comp, hsq]
  obtain ⟨eY, heY⟩ := hπYEq
  have hcompEq : IsBicategoricalEquivalence (eY.inv ≫ Ff ≫ FπX) := by
    have hinvEq : IsBicategoricalEquivalence eY.inv :=
      isBicategoricalEquivalence_of_twoIsos eY.inv eY.hom eY.counit.symm eY.unit.symm
    exact hinvEq.comp (hfEq.comp hπXEq)
  let QY' : SSet.QCat.{u} :=
    relativeInternalHomQCat WY' Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory ((Δ[n] : SSet.{u}) ⊗ Y) Q.obj Q.property WY')
  let QX' : SSet.QCat.{u} :=
    relativeInternalHomQCat WX' Q.obj
      (@relativeInternalHom_quasicategory_of_quasicategory ((Δ[n] : SSet.{u}) ⊗ X) Q.obj Q.property WX')
  let _ : Category (QY' ⟶ QX') := SSet.QCat.bicategory.homCategory QY' QX'
  have hrewrite : eY.inv ≫ Ff ≫ FπX = eY.inv ≫ FπY ≫ Fprod := by
    rw [hFsq]
  let α : eY.inv ≫ Ff ≫ FπX ≅ Fprod :=
    eqToIso hrewrite ≪≫
      eqToIso (Category.assoc eY.inv FπY Fprod).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso (congrArg (eY.inv ≫ ·) heY.symm) ≪≫ eY.counit) Fprod ≪≫
      eqToIso (Category.id_comp Fprod)
  exact isBicategoricalEquivalence_of_twoIso α hcompEq

/-- The diagonal simplicial set `diag(X)_n = (X_n)_n` of a bisimplicial set
`X : SimplexCategoryᵒᵖ ⥤ SSet.{u}`. -/
def bisimplicialDiagonal (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj Δ := (X.obj Δ).obj Δ
  map {Δ₁ Δ₂} f := (X.map f).app Δ₁ ≫ (X.obj Δ₂).map f
  map_id Δ := by
    rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      CategoryTheory.Functor.map_id]
  map_comp {Δ₁ Δ₂ Δ₃} f g := by
    rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
      Category.assoc, ← Category.assoc ((X.map g).app Δ₁),
      ← NatTrans.naturality (X.map g) f]
    simp only [Category.assoc]

/-- Functoriality of `bisimplicialDiagonal` on morphisms of bisimplicial sets. -/
def bisimplicialDiagonalMap {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) :
    bisimplicialDiagonal X ⟶ bisimplicialDiagonal Y where
  app Δ := (f.app Δ).app Δ
  naturality {Δ₁ Δ₂} g := by
    dsimp only [bisimplicialDiagonal]
    rw [Category.assoc, NatTrans.naturality (f.app Δ₂) g, ← Category.assoc,
      ← NatTrans.comp_app, NatTrans.naturality f g, NatTrans.comp_app, Category.assoc]

/-- A simplicial set viewed as a constant bisimplicial set. -/
def constBisimplicial (A : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj A

/-- The diagonal of a constant bisimplicial set is canonically isomorphic to the base simplicial
set. -/
def bisimplicialDiagonalConstIso (A : SSet.{u}) :
    bisimplicialDiagonal (constBisimplicial A) ≅ A where
  hom :=
    { app := fun _ ↦ 𝟙 _
      naturality := fun {Δ₁ Δ₂} f ↦ by
        dsimp [bisimplicialDiagonal, constBisimplicial]
        simp }
  inv :=
    { app := fun _ ↦ 𝟙 _
      naturality := fun {Δ₁ Δ₂} f ↦ by
        dsimp [bisimplicialDiagonal, constBisimplicial]
        simp }
  hom_inv_id := by ext Δ x; rfl
  inv_hom_id := by ext Δ x; rfl

/-- The projection `bisimplicialDiagonal X ⟶ A` induced by a morphism
`p : X ⟶ constBisimplicial A`. -/
def bisimplicialDiagonalProj (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (p : X ⟶ constBisimplicial A) :
    bisimplicialDiagonal X ⟶ A :=
  bisimplicialDiagonalMap p ≫ (bisimplicialDiagonalConstIso A).hom

/-- The edge marking on `bisimplicialDiagonal X` pulled back from `(A, WA)` along `p`. -/
def bisimplicialDiagonalMarking (X : SimplexCategoryᵒᵖ ⥤ SSet.{u}) (A : SSet.{u})
    (WA : EdgeMarking A) (p : X ⟶ constBisimplicial A) :
    EdgeMarking (bisimplicialDiagonal X) :=
  pullbackEdgeMarking WA (bisimplicialDiagonalProj X A p)

private lemma isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq
    {X Y : SSet.{u}} {WX₁ WX₂ : EdgeMarking X} {WY₁ WY₂ : EdgeMarking Y}
    (hX : WX₁ = WX₂) (hY : WY₁ = WY₂)
    (f : X ⟶ Y)
    (hf₁ : ∀ e : X _⦋1⦌, WX₁.marked e → WY₁.marked (f.app (op ⦋1⦌) e))
    (hf₂ : ∀ e : X _⦋1⦌, WX₂.marked e → WY₂.marked (f.app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u})
    (h : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX₁) (WY := WY₁) f hf₁ Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WX₂) (WY := WY₂) f hf₂ Q) := by
  subst hX hY
  exact h

/-- Finite iterated monomorphism pushout gluing for `W`-localization equivalences:
if two finite filtrations `F 0 ⟶ F 1 ⟶ … ⟶ F n` and `G 0 ⟶ G 1 ⟶ … ⟶ G n` are built by
successive pushouts along monomorphisms with a compatible comparison map `α_k : F k ⟶ G k`
that is a `W`-localization equivalence at stage `0` and on every attaching/cell piece, then
`α_n : F n ⟶ G n` is a `W`-localization equivalence. -/
theorem isBicategoricalEquivalence_relativeInternalHomPrecomp_of_iteratedMonoPushout
    (n : ℕ)
    (F G : Fin (n + 1) → SSet.{u})
    (WF : ∀ k, EdgeMarking (F k))
    (WG : ∀ k, EdgeMarking (G k))
    (α : ∀ k, F k ⟶ G k)
    (hα : ∀ k (e : (F k) _⦋1⦌), (WF k).marked e → (WG k).marked ((α k).app (op ⦋1⦌) e))
    (Q : SSet.QCat.{u})
    (h0 : IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking (WX := WF 0) (WY := WG 0) (α 0) (hα 0) Q))
    (hstep : ∀ (k : ℕ) (hk : k < n),
      let fk : Fin (n + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      let fk1 : Fin (n + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
      ∃ (A B A' B' : SSet.{u})
        (f : A ⟶ B) (g : A ⟶ F fk) (i' : B ⟶ F fk1) (g' : F fk ⟶ F fk1)
        (f' : A' ⟶ B') (g₁' : A' ⟶ G fk) (i'' : B' ⟶ G fk1) (g'' : G fk ⟶ G fk1)
        (_ : Mono f) (_ : Mono f')
        (_ : IsPushout f g i' g') (_ : IsPushout f' g₁' i'' g'')
        (αA : A ⟶ A') (αB : B ⟶ B')
        (hAB : αA ≫ f' = f ≫ αB)
        (_ : αA ≫ g₁' = g ≫ α fk)
        (hBD : αB ≫ i'' = i' ≫ α fk1)
        (_ : α fk ≫ g'' = g' ≫ α fk1),
        WF fk = pullbackEdgeMarking (WF fk1) g' ∧
        WG fk = pullbackEdgeMarking (WG fk1) g'' ∧
        IsBicategoricalEquivalence
          (relativeInternalHomPrecompQCatOfMarking
            (WX := pullbackEdgeMarking (WF fk1) i')
            (WY := pullbackEdgeMarking (WG fk1) i'')
            αB (fun e he ↦ by
              change (WG fk1).marked ((αB ≫ i'').app (op ⦋1⦌) e)
              rw [hBD]
              exact hα fk1 _ he) Q) ∧
        IsBicategoricalEquivalence
          (relativeInternalHomPrecompQCatOfMarking
            (WX := pullbackEdgeMarking (WF fk1) (f ≫ i'))
            (WY := pullbackEdgeMarking (WG fk1) (f' ≫ i''))
            αA (fun e he ↦ by
              change (WG fk1).marked ((αA ≫ f' ≫ i'').app (op ⦋1⦌) e)
              rw [← Category.assoc, hAB, Category.assoc, hBD, ← Category.assoc]
              exact hα fk1 _ he) Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := WF ⟨n, Nat.lt_succ_self n⟩)
        (WY := WG ⟨n, Nat.lt_succ_self n⟩)
        (α ⟨n, Nat.lt_succ_self n⟩) (hα ⟨n, Nat.lt_succ_self n⟩) Q) := by
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := WF ⟨k, Nat.lt_succ_of_le hk⟩)
          (WY := WG ⟨k, Nat.lt_succ_of_le hk⟩)
          (α ⟨k, Nat.lt_succ_of_le hk⟩) (hα ⟨k, Nat.lt_succ_of_le hk⟩) Q) from
    this n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact h0
  | succ k ih =>
    intro hk
    have hklt : k < n := hk
    have hprev := ih (Nat.le_of_lt hklt)
    obtain ⟨A, B, A', B', f, g, i', g', f', g₁', i'', g'', hmf, hmf', hpo, hpo',
      αA, αB, hAB, hAC, hBD, hCD, hWFk, hWGk, hEqB, hEqA⟩ := hstep k hklt
    have hEqC : IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking (WF ⟨k + 1, Nat.succ_lt_succ hklt⟩) g')
          (WY := pullbackEdgeMarking (WG ⟨k + 1, Nat.succ_lt_succ hklt⟩) g'')
          (α ⟨k, Nat.lt_succ_of_lt hklt⟩)
          (fun e he ↦ by
            change (WG ⟨k + 1, Nat.succ_lt_succ hklt⟩).marked
              ((α ⟨k, Nat.lt_succ_of_lt hklt⟩ ≫ g'').app (op ⦋1⦌) e)
            rw [hCD]
            exact hα _ _ he) Q) := by
      exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_marking_eq
        hWFk hWGk (α ⟨k, Nat.lt_succ_of_lt hklt⟩) _ _ Q hprev
    exact isBicategoricalEquivalence_relativeInternalHomPrecomp_of_isPushout
      hpo hpo' (WF ⟨k + 1, Nat.succ_lt_succ hklt⟩) (WG ⟨k + 1, Nat.succ_lt_succ hklt⟩)
      αA αB (α ⟨k, Nat.lt_succ_of_lt hklt⟩) (α ⟨k + 1, Nat.succ_lt_succ hklt⟩)
      hAB hAC hBD hCD (hα ⟨k + 1, Nat.succ_lt_succ hklt⟩) Q hEqA hEqB hEqC

/-- Bisimplicial diagonal `W`-localization upgrade via skeletal monomorphism filtrations and
`QCatIsofibration` tower limits: given a morphism `f : X ⟶ Y` of bisimplicial sets over `(A, WA)`
whose diagonals are filtered by compatible monomorphism towers `FX, FY : ℕ → SSet.{u}` with
levelwise `W`-localization equivalences, the induced map on `relativeInternalHomQCat` is a
bicategorical equivalence whenever the corresponding `QCatIsofibration` tower limit preserves
bicategorical equivalences. -/
theorem bisimplicialDiagonalMap_isWLocalizationEquivalence_of_towerLimit
    {X Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {A : SSet.{u}} (WA : EdgeMarking A)
    (pX : X ⟶ constBisimplicial A) (pY : Y ⟶ constBisimplicial A)
    (f : X ⟶ Y) (hpf : f ≫ pY = pX)
    (Q : SSet.QCat.{u})
    (FX FY : ℕ → SSet.{u})
    (ιX : ∀ n, FX n ⟶ bisimplicialDiagonal X)
    (ιY : ∀ n, FY n ⟶ bisimplicialDiagonal Y)
    (tX : ∀ n, FX n ⟶ FX (n + 1))
    (tY : ∀ n, FY n ⟶ FY (n + 1))
    [∀ n, Mono (tX n)] [∀ n, Mono (tY n)]
    (htX : ∀ n, tX n ≫ ιX (n + 1) = ιX n)
    (htY : ∀ n, tY n ≫ ιY (n + 1) = ιY n)
    (α : ∀ n, FX n ⟶ FY n)
    (hα_compat : ∀ n, α n ≫ ιY n = ιX n ≫ bisimplicialDiagonalMap f)
    (hα_level : ∀ n,
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking (bisimplicialDiagonalMarking X A WA pX) (ιX n))
          (WY := pullbackEdgeMarking (bisimplicialDiagonalMarking Y A WA pY) (ιY n))
          (α n)
          (fun e he ↦ by
            change WA.marked
              ((α n ≫ ιY n ≫ bisimplicialDiagonalProj Y A pY).app (op ⦋1⦌) e)
            rw [← Category.assoc, hα_compat n, Category.assoc]
            have hproj : bisimplicialDiagonalMap f ≫ bisimplicialDiagonalProj Y A pY =
                bisimplicialDiagonalProj X A pX := by
              dsimp only [bisimplicialDiagonalProj]
              rw [← Category.assoc]
              have hmap : bisimplicialDiagonalMap f ≫ bisimplicialDiagonalMap pY =
                  bisimplicialDiagonalMap pX := by
                rw [← hpf]
                ext Δ x; rfl
              rw [hmap]
            rw [hproj]
            exact he) Q))
    (htower :
      (∀ n, QCatIsofibration
        (relativeInternalHomPrecompOfMarking
          (WX := pullbackEdgeMarking (bisimplicialDiagonalMarking X A WA pX) (ιX n))
          (WY := pullbackEdgeMarking (bisimplicialDiagonalMarking X A WA pX) (ιX (n + 1)))
          (tX n) (fun e he ↦ by
            change (bisimplicialDiagonalMarking X A WA pX).marked
              ((tX n ≫ ιX (n + 1)).app (op ⦋1⦌) e)
            rw [htX n]; exact he) Q)) →
      (∀ n, QCatIsofibration
        (relativeInternalHomPrecompOfMarking
          (WX := pullbackEdgeMarking (bisimplicialDiagonalMarking Y A WA pY) (ιY n))
          (WY := pullbackEdgeMarking (bisimplicialDiagonalMarking Y A WA pY) (ιY (n + 1)))
          (tY n) (fun e he ↦ by
            change (bisimplicialDiagonalMarking Y A WA pY).marked
              ((tY n ≫ ιY (n + 1)).app (op ⦋1⦌) e)
            rw [htY n]; exact he) Q)) →
      (∀ n, IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := pullbackEdgeMarking (bisimplicialDiagonalMarking X A WA pX) (ιX n))
          (WY := pullbackEdgeMarking (bisimplicialDiagonalMarking Y A WA pY) (ιY n))
          (α n)
          (fun e he ↦ by
            change WA.marked
              ((α n ≫ ιY n ≫ bisimplicialDiagonalProj Y A pY).app (op ⦋1⦌) e)
            rw [← Category.assoc, hα_compat n, Category.assoc]
            have hproj : bisimplicialDiagonalMap f ≫ bisimplicialDiagonalProj Y A pY =
                bisimplicialDiagonalProj X A pX := by
              dsimp only [bisimplicialDiagonalProj]
              rw [← Category.assoc]
              have hmap : bisimplicialDiagonalMap f ≫ bisimplicialDiagonalMap pY =
                  bisimplicialDiagonalMap pX := by
                rw [← hpf]
                ext Δ x; rfl
              rw [hmap]
            rw [hproj]
            exact he) Q)) →
      IsBicategoricalEquivalence
        (relativeInternalHomPrecompQCatOfMarking
          (WX := bisimplicialDiagonalMarking X A WA pX)
          (WY := bisimplicialDiagonalMarking Y A WA pY)
          (bisimplicialDiagonalMap f)
          (fun e he ↦ by
            change WA.marked
              ((bisimplicialDiagonalMap f ≫ bisimplicialDiagonalProj Y A pY).app (op ⦋1⦌) e)
            dsimp only [bisimplicialDiagonalProj]
            rw [← Category.assoc]
            have hmap : bisimplicialDiagonalMap f ≫ bisimplicialDiagonalMap pY =
                bisimplicialDiagonalMap pX := by
              rw [← hpf]
              ext Δ x; rfl
            rw [hmap]
            exact he) Q)) :
    IsBicategoricalEquivalence
      (relativeInternalHomPrecompQCatOfMarking
        (WX := bisimplicialDiagonalMarking X A WA pX)
        (WY := bisimplicialDiagonalMarking Y A WA pY)
        (bisimplicialDiagonalMap f)
        (fun e he ↦ by
          change WA.marked
            ((bisimplicialDiagonalMap f ≫ bisimplicialDiagonalProj Y A pY).app (op ⦋1⦌) e)
          dsimp only [bisimplicialDiagonalProj]
          rw [← Category.assoc]
          have hmap : bisimplicialDiagonalMap f ≫ bisimplicialDiagonalMap pY =
              bisimplicialDiagonalMap pX := by
            rw [← hpf]
            ext Δ x; rfl
          rw [hmap]
          exact he) Q) := by
  refine htower (fun n ↦ ?_) (fun n ↦ ?_) hα_level
  · exact qcatIsofibration_relativeInternalHomPrecomp_of_mono (tX n) _ Q
  · exact qcatIsofibration_relativeInternalHomPrecomp_of_mono (tY n) _ Q

end SimplexContractibilityAndBisimplicialDiagonal

end LeanLCAExactChallenge.Infinity
