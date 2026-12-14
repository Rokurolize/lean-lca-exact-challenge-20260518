import LeanLCAExactChallenge.Infinity.QCatIsofibrationGluing
import LeanLCAExactChallenge.Infinity.SSetDiagonalLocalization

/-!
# Acyclic `QCatIsofibration`s are Trivial Fibrations & Equivalence-Path Factorization

This file proves two core Joyal model-structure ingredients in `SSet.QCat.{u}`:

1. **Section 1 (`AcyclicQCatIsofibrationTrivial`)**: Every `QCatIsofibration` `p : E ⟶ B`
   between quasicategories that is a bicategorical equivalence (`IsBicategoricalEquivalence p`)
   has the right lifting property against all monomorphisms (`(monomorphisms SSet.{u}).rlp p.hom`).
   - `m = 0`: essential surjectivity + `equivalenceIntervalExtension_of_edgeIsEquivalence` +
     `QCatIsofibration.liftEquivInterval`.
   - `m ≥ 1`: `relativeHomotopyLift_of_isBicategoricalEquivalence` produces a relative homotopy
     `K : Δ[m] ⟶ ihom Δ[1] B` constant on `∂Δ[m]`; descending inner-horn prism induction
     (`Λ[m+1, m], ..., Λ[m+1, 1]`) reduces to a degenerate left outer horn `Λ[m+1, 0]`,
     which is lifted by the 3-step `degenerateLeftOuterHorn_lift` lemma using only
     `SSet.InnerFibration p.hom` and `hasAllSpecialLeftHornFillers_direct B.obj`.

2. **Section 2 (`QCatEquivPathSpaceFactorization`)**: Functorial equivalence-path-space
   factorization `E_f := A ×_B B^J` for any morphism `f : A ⟶ B` in `SSet.QCat.{u}` (where
   `J = nerve EquivalenceInterval`), giving `A ⟶ E_f ⟶ B` with `E_f ⟶ A` in
   `monomorphisms.rlp`, `A ⟶ E_f` a bicategorical equivalence, `E_f ⟶ B` a `QCatIsofibration`
   (and in `monomorphisms.rlp` when `f` is a bicategorical equivalence), together with
   tower-level functoriality.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Opposite MonoidalCategory
open SSet
open scoped Simplicial

namespace LeanLCAExactChallenge.Infinity

section AcyclicQCatIsofibrationTrivial

/-! ### Helper 1: Constructing morphisms out of a horn `Λ[n + 1, i]` -/

/-- Factor a morphism `f : Δ ⟶ ⦋n + 1⦌` in `SimplexCategory` whose image misses `j : Fin (n + 2)`
through `SimplexCategory.δ j : ⦋n⦌ ⟶ ⦋n + 1⦌`. -/
private lemma exists_factor_thru_δ {Δ : SimplexCategory} {n : ℕ} (j : Fin (n + 2))
    (f : Δ ⟶ ⦋n + 1⦌) (hj : j ∉ Set.range f.toOrderHom) :
    ∃ g : Δ ⟶ ⦋n⦌, g ≫ SimplexCategory.δ j = f := by
  have hne : ∀ a : Fin (Δ.len + 1), f.toOrderHom a ≠ j := fun a h ↦ hj ⟨a, h⟩
  let gFun : Fin (Δ.len + 1) → Fin (n + 1) := fun a ↦
    if h : (f.toOrderHom a).val < j.val then ⟨(f.toOrderHom a).val, by omega⟩
    else ⟨(f.toOrderHom a).val - 1, by
      have hlt : (f.toOrderHom a).val < n + 2 := (f.toOrderHom a).isLt
      have hne' : (f.toOrderHom a).val ≠ j.val := fun heq ↦ hne a (Fin.ext heq)
      omega⟩
  have hgMono : Monotone gFun := by
    intro a b hab
    have hfab : (f.toOrderHom a).val ≤ (f.toOrderHom b).val := f.toOrderHom.monotone hab
    have hnea : (f.toOrderHom a).val ≠ j.val := fun heq ↦ hne a (Fin.ext heq)
    have hneb : (f.toOrderHom b).val ≠ j.val := fun heq ↦ hne b (Fin.ext heq)
    change (gFun a).val ≤ (gFun b).val
    dsimp only [gFun]
    split_ifs <;> simp only [] <;> omega
  refine ⟨SimplexCategory.Hom.mk ⟨gFun, hgMono⟩, ?_⟩
  ext a
  have hnea : (f.toOrderHom a).val ≠ j.val := fun heq ↦ hne a (Fin.ext heq)
  change (j.succAbove (gFun a)).val = (f.toOrderHom a).val
  dsimp only [gFun, Fin.succAbove]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h2; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h3; omega
  · simp only [Fin.val_succ]; omega

/-- Extensionality for morphisms out of `Λ[n + 1, i]` via the face inclusions `SSet.horn.ι`. -/
private lemma horn_hom_ext_ι {X : SSet.{u}} {n : ℕ} {i : Fin (n + 2)}
    {f g : (Λ[n + 1, i] : SSet.{u}) ⟶ X}
    (h : ∀ (j : Fin (n + 2)) (hj : j ≠ i), SSet.horn.ι i j hj ≫ f = SSet.horn.ι i j hj ≫ g) :
    f = g := by
  apply SSet.horn.hom_ext
  intro j hj
  have h1 := congrArg SSet.yonedaEquiv (h j hj)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι] at h1
  exact h1

/-- Construct a morphism `(Λ[n + 1, i] : SSet.{u}) ⟶ X` from a compatible family of faces
`faces j hj : Δ[n] ⟶ X` (`j ≠ i`). -/
private noncomputable def hornDesc {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (faces : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ X))
    (hcompat : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 2)) (h₁ : j₁ ≠ i)
      (j₂ : Fin (n + 2)) (h₂ : j₂ ≠ i) (g₁ g₂ : Δ.unop ⟶ ⦋n⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (faces j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (faces j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂)) :
    (Λ[n + 1, i] : SSet.{u}) ⟶ X where
  app Δ := TypeCat.ofHom fun x ↦ by
    have hex : ∃ (j : Fin (n + 2)) (_ : j ≠ i) (g : Δ.unop ⟶ ⦋n⦌),
        g ≫ SimplexCategory.δ j = SSet.stdSimplex.objEquiv x.1 := by
      have hmem : x.1 ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋Δ.unop.len⦌) :=
        x.2
      obtain ⟨j, hj_ne, hj_range⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 hmem
      obtain ⟨g, hg⟩ := exists_factor_thru_δ j (SSet.stdSimplex.objEquiv x.1) hj_range
      exact ⟨j, hj_ne, g, hg⟩
    exact (faces hex.choose hex.choose_spec.choose).app Δ
      (SSet.stdSimplex.objEquiv.symm hex.choose_spec.choose_spec.choose)
  naturality {Δ₁ Δ₂} α := by
    apply ConcreteCategory.hom_ext; intro x
    dsimp only [TypeCat.ofHom]
    have hex1 : ∃ (j : Fin (n + 2)) (_ : j ≠ i) (g : Δ₁.unop ⟶ ⦋n⦌),
        g ≫ SimplexCategory.δ j = SSet.stdSimplex.objEquiv x.1 := by
      obtain ⟨j, hj_ne, hj_range⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 x.2
      obtain ⟨g, hg⟩ := exists_factor_thru_δ j (SSet.stdSimplex.objEquiv x.1) hj_range
      exact ⟨j, hj_ne, g, hg⟩
    let j₁ := hex1.choose
    have hj₁ : j₁ ≠ i := hex1.choose_spec.choose
    let g₁ := hex1.choose_spec.choose_spec.choose
    have hg₁ : g₁ ≫ SimplexCategory.δ j₁ = SSet.stdSimplex.objEquiv x.1 :=
      hex1.choose_spec.choose_spec.choose_spec
    have hex2 : ∃ (j : Fin (n + 2)) (_ : j ≠ i) (g : Δ₂.unop ⟶ ⦋n⦌),
        g ≫ SimplexCategory.δ j =
          SSet.stdSimplex.objEquiv (((Λ[n + 1, i] : SSet.{u}).map α x).1) := by
      obtain ⟨j, hj_ne, hj_range⟩ :=
        (SSet.mem_horn_iff_notMem_range (((Λ[n + 1, i] : SSet.{u}).map α x).1) i).1
          (((Λ[n + 1, i] : SSet.{u}).map α x).2)
      obtain ⟨g, hg⟩ := exists_factor_thru_δ j
        (SSet.stdSimplex.objEquiv (((Λ[n + 1, i] : SSet.{u}).map α x).1)) hj_range
      exact ⟨j, hj_ne, g, hg⟩
    let j₂ := hex2.choose
    have hj₂ : j₂ ≠ i := hex2.choose_spec.choose
    let g₂ := hex2.choose_spec.choose_spec.choose
    have hg₂ : g₂ ≫ SimplexCategory.δ j₂ =
        SSet.stdSimplex.objEquiv (((Λ[n + 1, i] : SSet.{u}).map α x).1) :=
      hex2.choose_spec.choose_spec.choose_spec
    have hcomp_eq : g₂ ≫ SimplexCategory.δ j₂ = (α.unop ≫ g₁) ≫ SimplexCategory.δ j₁ := by
      rw [Category.assoc, hg₁, hg₂]
      rfl
    have h1 := hcompat Δ₂ j₂ hj₂ j₁ hj₁ g₂ (α.unop ≫ g₁) hcomp_eq
    have h2 : (faces j₁ hj₁).app Δ₂ (SSet.stdSimplex.objEquiv.symm (α.unop ≫ g₁)) =
        X.map α ((faces j₁ hj₁).app Δ₁ (SSet.stdSimplex.objEquiv.symm g₁)) :=
      NatTrans.naturality_apply (faces j₁ hj₁) α (SSet.stdSimplex.objEquiv.symm g₁)
    exact h1.trans h2

private lemma horn_ι_comp_hornDesc {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (faces : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ X))
    (hcompat : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 2)) (h₁ : j₁ ≠ i)
      (j₂ : Fin (n + 2)) (h₂ : j₂ ≠ i) (g₁ g₂ : Δ.unop ⟶ ⦋n⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (faces j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (faces j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂))
    (j : Fin (n + 2)) (hj : j ≠ i) :
    SSet.horn.ι i j hj ≫ hornDesc i faces hcompat = faces j hj := by
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro y
  change (hornDesc i faces hcompat).app Δ ((SSet.horn.ι i j hj).app Δ y) = (faces j hj).app Δ y
  dsimp only [hornDesc, TypeCat.ofHom]
  have hval : SSet.stdSimplex.objEquiv ((SSet.horn.ι i j hj).app Δ y).1 =
      SSet.stdSimplex.objEquiv y ≫ SimplexCategory.δ j := by
    have hι := congrArg (fun φ ↦ SSet.stdSimplex.objEquiv (φ.app Δ y)) (SSet.horn.ι_ι i j hj)
    exact hι
  set x := (SSet.horn.ι i j hj).app Δ y
  have hex : ∃ (j' : Fin (n + 2)) (_ : j' ≠ i) (g' : Δ.unop ⟶ ⦋n⦌),
      g' ≫ SimplexCategory.δ j' = SSet.stdSimplex.objEquiv x.1 := by
    obtain ⟨j', hj'_ne, hj'_range⟩ := (SSet.mem_horn_iff_notMem_range x.1 i).1 x.2
    obtain ⟨g', hg'⟩ := exists_factor_thru_δ j' (SSet.stdSimplex.objEquiv x.1) hj'_range
    exact ⟨j', hj'_ne, g', hg'⟩
  have h1 := hcompat Δ hex.choose hex.choose_spec.choose j hj
    hex.choose_spec.choose_spec.choose (SSet.stdSimplex.objEquiv y)
    (hex.choose_spec.choose_spec.choose_spec.trans hval)
  change (faces hex.choose hex.choose_spec.choose).app Δ
      (SSet.stdSimplex.objEquiv.symm hex.choose_spec.choose_spec.choose) =
    (faces j hj).app Δ y
  simpa only [Equiv.symm_apply_apply] using h1

private lemma fin_succAbove_val {k : ℕ} (j : Fin (k + 1)) (x : Fin k) :
    (j.succAbove x).val = if x.val < j.val then x.val else x.val + 1 := by
  by_cases h : x.val < j.val
  · simp [h, Fin.succAbove_of_castSucc_lt j x h]
  · simp [h, Fin.succAbove_of_le_castSucc j x (Nat.le_of_not_lt h)]

private lemma fin_predAbove_val {k : ℕ} (i : Fin (k + 1)) (y : Fin (k + 2)) :
    (i.predAbove y).val = if y.val ≤ i.val then y.val else y.val - 1 := by
  dsimp only [Fin.predAbove]
  split_ifs with h1 h2
  · exfalso; change i.val < y.val at h1; omega
  · simp
  · rfl
  · exfalso; change ¬ (i.val < y.val) at h1; omega

/-! ### Helper 2: 3-step degenerate left outer horn lifting for inner fibrations -/

/-- Every `InnerFibration` `p : E ⟶ B` between quasicategories lifts a left outer horn
`Λ[n + 2, 0] ↪ Δ[n + 2]` whose restriction to `Λ[n + 2, 0]` is the degenerate simplex
`s_0(f) = stdSimplex.map (σ 0) ≫ f` for some `f : Δ[n + 1] ⟶ E`. -/
theorem degenerateLeftOuterHorn_lift
    {E B : SSet.{u}} [SSet.Quasicategory E] [SSet.Quasicategory B]
    (p : E ⟶ B) [SSet.InnerFibration p]
    (n : ℕ) (f : (Δ[n + 1] : SSet.{u}) ⟶ E) (v : (Δ[n + 2] : SSet.{u}) ⟶ B)
    (hcomm : (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ v =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2))) ≫ f ≫ p) :
    ∃ vLift : (Δ[n + 2] : SSet.{u}) ⟶ E,
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ vLift =
        (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2))) ≫ f ∧
      vLift ≫ p = v := by
  let σ0 : ⦋n + 2⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.σ (0 : Fin (n + 2))
  let σ00 : ⦋n + 3⦌ ⟶ ⦋n + 1⦌ :=
    SimplexCategory.σ (0 : Fin (n + 3)) ≫ SimplexCategory.σ (0 : Fin (n + 2))
  have h0v : (0 : Fin (n + 4)).val = 0 := rfl
  have h1v : (1 : Fin (n + 4)).val = 1 := by change 1 % (n + 4) = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2v : (2 : Fin (n + 4)).val = 2 := by change 2 % (n + 4) = 2; exact Nat.mod_eq_of_lt (by omega)
  have h3v : (3 : Fin (n + 4)).val = 3 := by change 3 % (n + 4) = 3; exact Nat.mod_eq_of_lt (by omega)
  have h1ne0 : (1 : Fin (n + 4)) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; omega
  have h1ne2 : (1 : Fin (n + 4)) ≠ 2 := fun h ↦ by have := congrArg Fin.val h; omega
  have h2ne0 : (2 : Fin (n + 4)) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; omega
  have h3ne0 : (3 : Fin (n + 4)) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; omega
  have h3ne2 : (3 : Fin (n + 4)) ≠ 2 := fun h ↦ by have := congrArg Fin.val h; omega
  have hδ0_σ00 : SimplexCategory.δ (0 : Fin (n + 4)) ≫ σ00 = σ0 := by
    dsimp only [σ00, σ0]
    rw [← Category.assoc]
    change (SimplexCategory.δ (0 : Fin (n + 3)).castSucc ≫ SimplexCategory.σ (0 : Fin (n + 3))) ≫ _ = _
    rw [SimplexCategory.δ_comp_σ_self, Category.id_comp]
  have hδ1_σ00 : SimplexCategory.δ (1 : Fin (n + 4)) ≫ σ00 = σ0 := by
    dsimp only [σ00, σ0]
    rw [← Category.assoc]
    change (SimplexCategory.δ (0 : Fin (n + 3)).succ ≫ SimplexCategory.σ (0 : Fin (n + 3))) ≫ _ = _
    rw [SimplexCategory.δ_comp_σ_succ, Category.id_comp]
  have hδ2_σ00 : SimplexCategory.δ (2 : Fin (n + 4)) ≫ σ00 = σ0 := by
    dsimp only [σ00, σ0]
    ext a
    change ((0 : Fin (n + 2)).predAbove
        ((0 : Fin (n + 3)).predAbove ((2 : Fin (n + 4)).succAbove a))).val =
      ((0 : Fin (n + 2)).predAbove a).val
    rw [fin_predAbove_val, fin_predAbove_val, fin_predAbove_val, fin_succAbove_val, h2v]
    simp only [Fin.val_zero]
    rcases a with ⟨_|_|a, ha⟩ <;> simp
  -- Step 1: Build the special left outer horn `Λ[n + 3, 0] ⟶ B` with `d_2 = v` and
  -- `d_j = δ j ≫ σ00 ≫ f ≫ p` for all `j ≠ 0, 2`.
  let facesB : ∀ j : Fin (n + 4), j ≠ 0 → ((Δ[n + 2] : SSet.{u}) ⟶ B) := fun j _ ↦
    if j = 2 then v
    else SSet.stdSimplex.map (SimplexCategory.δ j ≫ σ00) ≫ f ≫ p
  have hcompatB : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 4)) (h₁ : j₁ ≠ 0)
      (j₂ : Fin (n + 4)) (h₂ : j₂ ≠ 0) (g₁ g₂ : Δ.unop ⟶ ⦋n + 2⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (facesB j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (facesB j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂) := by
    have hv_eq : ∀ (Δ : SimplexCategoryᵒᵖ) (j' : Fin (n + 4)) (hj'0 : j' ≠ 0) (hj'2 : j' ≠ 2)
        (g g' : Δ.unop ⟶ ⦋n + 2⦌),
        g ≫ SimplexCategory.δ 2 = g' ≫ SimplexCategory.δ j' →
        v.app Δ (SSet.stdSimplex.objEquiv.symm g) =
          (SSet.stdSimplex.map (SimplexCategory.δ j' ≫ σ00) ≫ f ≫ p).app Δ
            (SSet.stdSimplex.objEquiv.symm g') := by
      intro Δ j' hj'0 hj'2 g g' hgg
      let k : Fin (n + 3) :=
        if hlt : j'.val < 2 then ⟨j'.val, by omega⟩
        else ⟨j'.val - 1, by omega⟩
      have hk_succ : (2 : Fin (n + 4)).succAbove k = j' := by
        apply Fin.ext
        rw [fin_succAbove_val, h2v]
        dsimp only [k]
        have hj2v : j'.val ≠ 2 := fun h ↦ hj'2 (Fin.ext h)
        split_ifs <;> simp_all <;> omega
      have hk_ne0 : k ≠ 0 := by
        intro h0
        have := hk_succ
        rw [h0] at this
        exact hj'0 this.symm
      have hmem : SSet.stdSimplex.objEquiv.symm g ∈
          (Λ[n + 2, (0 : Fin (n + 3))] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj Δ :=
        (SSet.mem_horn_iff_notMem_range (SSet.stdSimplex.objEquiv.symm g) 0).2
          ⟨k, hk_ne0, by
            rintro ⟨a, ha⟩
            have ha' : g.toOrderHom a = k := ha
            have h1 : (g ≫ SimplexCategory.δ 2).toOrderHom a = j' := by
              change (2 : Fin (n + 4)).succAbove (g.toOrderHom a) = j'
              rw [ha']
              exact hk_succ
            rw [hgg] at h1
            exact Fin.succAbove_ne j' (g'.toOrderHom a) h1⟩
      have hv_on_horn := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm Δ)
        ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩
      change v.app Δ (SSet.stdSimplex.objEquiv.symm g) =
        (SSet.stdSimplex.map σ0 ≫ f ≫ p).app Δ (SSet.stdSimplex.objEquiv.symm g) at hv_on_horn
      rw [hv_on_horn]
      have hσ_eq : g ≫ σ0 = g' ≫ (SimplexCategory.δ j' ≫ σ00) := by
        rw [← hδ2_σ00, ← Category.assoc, hgg, Category.assoc]
      change (f ≫ p).app Δ (SSet.stdSimplex.objEquiv.symm (g ≫ σ0)) =
        (f ≫ p).app Δ (SSet.stdSimplex.objEquiv.symm (g' ≫ (SimplexCategory.δ j' ≫ σ00)))
      rw [hσ_eq]
    intro Δ j₁ h₁ j₂ h₂ g₁ g₂ hgg
    dsimp only [facesB]
    by_cases hj₁2 : j₁ = 2 <;> by_cases hj₂2 : j₂ = 2
    · subst hj₁2; subst hj₂2
      simp only [↓reduceIte]
      have hg : g₁ = g₂ := (cancel_mono (SimplexCategory.δ (2 : Fin (n + 4)))).1 hgg
      rw [hg]
    · subst hj₁2
      simp only [↓reduceIte, hj₂2]
      exact hv_eq Δ j₂ h₂ hj₂2 g₁ g₂ hgg
    · subst hj₂2
      simp only [↓reduceIte, hj₁2]
      exact (hv_eq Δ j₁ h₁ hj₁2 g₂ g₁ hgg.symm).symm
    · simp only [hj₁2, hj₂2, ↓reduceIte]
      have hσ_eq : g₁ ≫ (SimplexCategory.δ j₁ ≫ σ00) = g₂ ≫ (SimplexCategory.δ j₂ ≫ σ00) := by
        calc g₁ ≫ (SimplexCategory.δ j₁ ≫ σ00)
            = (g₁ ≫ SimplexCategory.δ j₁) ≫ σ00 := (Category.assoc _ _ _).symm
          _ = (g₂ ≫ SimplexCategory.δ j₂) ≫ σ00 := by rw [hgg]
          _ = g₂ ≫ (SimplexCategory.δ j₂ ≫ σ00) := Category.assoc _ _ _
      change (f ≫ p).app Δ (SSet.stdSimplex.objEquiv.symm (g₁ ≫ (SimplexCategory.δ j₁ ≫ σ00))) =
        (f ≫ p).app Δ (SSet.stdSimplex.objEquiv.symm (g₂ ≫ (SimplexCategory.δ j₂ ≫ σ00)))
      rw [hσ_eq]
  let hornB : (Λ[n + 3, (0 : Fin (n + 4))] : SSet.{u}) ⟶ B := hornDesc 0 facesB hcompatB
  have hhornB_face : ∀ (j : Fin (n + 4)) (hj : j ≠ 0),
      SSet.horn.ι 0 j hj ≫ hornB = facesB j hj :=
    horn_ι_comp_hornDesc 0 facesB hcompatB
  let b0 : B _⦋0⦌ := (f ≫ p).app (op ⦋0⦌) (SSet.stdSimplex.const (n + 1) 0 (op ⦋0⦌))
  have hlead_eq : specialLeftHornEdge (n := n + 1) hornB = (SSet.Edge.id b0).edge := by
    let e01 : ⦋1⦌ ⟶ ⦋n + 2⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun i ↦ ⟨i.val, by have hi : i.val < 2 := i.isLt; change i.val < n + 3; omega⟩,
          fun a b h ↦ h⟩
    have hfac : specialLeftHornLeadingEdge.{u} (n + 1) =
        SSet.stdSimplex.map e01 ≫ SSet.horn.ι (0 : Fin (n + 4)) (3 : Fin (n + 4)) h3ne0 := by
      apply (cancel_mono (SSet.horn (n + 3) (0 : Fin (n + 4))).ι).1
      rw [specialLeftHornLeadingEdge_ι, Category.assoc, SSet.horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.ext
      intro i
      fin_cases i <;> rfl
    unfold specialLeftHornEdge
    rw [hfac, Category.assoc, hhornB_face (3 : Fin (n + 4)) h3ne0]
    dsimp only [facesB]
    simp only [h3ne2, ↓reduceIte]
    rw [← Category.assoc, ← Functor.map_comp]
    have hconst : e01 ≫ SimplexCategory.δ (3 : Fin (n + 4)) ≫ σ00 =
        SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 := by
      ext i
      fin_cases i <;> rfl
    rw [hconst, Functor.map_comp, Category.assoc]
    have hσ_const : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext i; fin_cases i <;> rfl
    have hyon : SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
          SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ f ≫ p) =
        B.map (SimplexCategory.σ (0 : Fin 1)).op b0 := by
      rw [← hσ_const, SSet.yonedaEquiv_comp]
      have hnat := ConcreteCategory.congr_hom
        ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ f ≫ p).naturality
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      exact hnat
    exact hyon
  have hlead_equiv : EdgeIsEquivalence (SSet.Edge.mk' (specialLeftHornEdge (n := n + 1) hornB)) :=
    edgeIsEquivalence_of_edge_eq _ (SSet.Edge.id b0) hlead_eq (edgeIsEquivalence_id b0)
  obtain ⟨τ, hτ⟩ := hasAllSpecialLeftHornFillers_direct B (n + 1) hornB hlead_equiv
  have hτ_face : ∀ (j : Fin (n + 4)) (hj : j ≠ 0),
      SSet.stdSimplex.δ j ≫ τ = facesB j hj := by
    intro j hj
    rw [← SSet.horn.ι_ι (0 : Fin (n + 4)) j hj, Category.assoc, hτ, hhornB_face j hj]
  -- Step 2: Lift `d_0(τ)` along `p` using the inner horn `Λ[n + 2, 1] ↪ Δ[n + 2]`.
  have hsq_w : CommSq
      ((SSet.horn (n + 2) (1 : Fin (n + 3))).ι ≫ SSet.stdSimplex.map σ0 ≫ f)
      (SSet.horn (n + 2) (1 : Fin (n + 3))).ι p
      (SSet.stdSimplex.δ (0 : Fin (n + 4)) ≫ τ) := by
    constructor
    apply horn_hom_ext_ι
    intro j hj
    simp only [← Category.assoc, SSet.horn.ι_ι]
    by_cases hj0 : j = 0
    · subst hj0
      have hδ00 : SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ SSet.stdSimplex.δ (0 : Fin (n + 4)) =
          SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ SSet.stdSimplex.δ (1 : Fin (n + 4)) := by
        change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg SSet.stdSimplex.map (SimplexCategory.δ_comp_δ (Fin.zero_le (0 : Fin (n + 3)))).symm
      rw [Category.assoc, Category.assoc, hδ00, Category.assoc,
        hτ_face (1 : Fin (n + 4)) h1ne0]
      dsimp only [facesB]
      simp only [h1ne2, ↓reduceIte, hδ1_σ00]
    · have hj_succ_ne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
      have hj_succ_ne2 : j.succ ≠ 2 := by
        intro h2
        apply hj
        apply Fin.ext
        have := congrArg Fin.val h2
        rw [Fin.val_succ, h2v] at this
        have h1v3 : (1 : Fin (n + 3)).val = 1 := by
          change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
        omega
      have hδ0j : SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ (0 : Fin (n + 4)) =
          SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ SSet.stdSimplex.δ j.succ := by
        change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact (SimplexCategory.δ_comp_δ (Fin.zero_le j)).symm
      rw [Category.assoc, Category.assoc, hδ0j, Category.assoc, hτ_face j.succ hj_succ_ne0]
      dsimp only [facesB]
      simp only [hj_succ_ne2, ↓reduceIte]
      change (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ SSet.stdSimplex.map σ0) ≫ f ≫ p =
        SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 3))) ≫
          SSet.stdSimplex.map (SimplexCategory.δ j.succ ≫ σ00) ≫ f ≫ p
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      have hcomp : SimplexCategory.δ j ≫ σ0 =
          SimplexCategory.δ (0 : Fin (n + 3)) ≫ SimplexCategory.δ j.succ ≫ σ00 := by
        calc SimplexCategory.δ j ≫ σ0
            = SimplexCategory.δ j ≫ SimplexCategory.δ (0 : Fin (n + 4)) ≫ σ00 := by rw [hδ0_σ00]
          _ = (SimplexCategory.δ j ≫ SimplexCategory.δ (0 : Fin (n + 3)).castSucc) ≫ σ00 :=
              (Category.assoc _ _ _).symm
          _ = (SimplexCategory.δ (0 : Fin (n + 3)) ≫ SimplexCategory.δ j.succ) ≫ σ00 := by
              rw [← SimplexCategory.δ_comp_δ (Fin.zero_le j)]
          _ = SimplexCategory.δ (0 : Fin (n + 3)) ≫ SimplexCategory.δ j.succ ≫ σ00 :=
              Category.assoc _ _ _
      rw [hcomp, Category.assoc]
  have hinner1 : HasLiftingProperty (SSet.horn (n + 2) (1 : Fin (n + 3))).ι p :=
    (SSet.innerFibration_iff p).1 inferInstance _
      (SSet.horn_ι_mem_innerHornInclusions
        (by
          change (0 : Fin (n + 3)).val < (1 : Fin (n + 3)).val
          have h0 : (0 : Fin (n + 3)).val = 0 := rfl
          have h1 : (1 : Fin (n + 3)).val = 1 := by change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
          omega)
        (by
          change (1 : Fin (n + 3)).val < (Fin.last (n + 2)).val
          have h1 : (1 : Fin (n + 3)).val = 1 := by change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1, Fin.val_last]; omega))
  let w : (Δ[n + 2] : SSet.{u}) ⟶ E := hsq_w.lift
  have hw_left : (SSet.horn (n + 2) (1 : Fin (n + 3))).ι ≫ w =
      (SSet.horn (n + 2) (1 : Fin (n + 3))).ι ≫ SSet.stdSimplex.map σ0 ≫ f := hsq_w.fac_left
  have hw_right : w ≫ p = SSet.stdSimplex.δ (0 : Fin (n + 4)) ≫ τ := hsq_w.fac_right
  -- Step 3: Build the inner horn `Λ[n + 3, 2] ⟶ E` with `d_0 = w` and `d_j = δ j ≫ σ00 ≫ f` for `j ≠ 0, 2`.
  let facesE : ∀ j : Fin (n + 4), j ≠ 2 → ((Δ[n + 2] : SSet.{u}) ⟶ E) := fun j _ ↦
    if j = 0 then w
    else SSet.stdSimplex.map (SimplexCategory.δ j ≫ σ00) ≫ f
  have hcompatE : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 4)) (h₁ : j₁ ≠ 2)
      (j₂ : Fin (n + 4)) (h₂ : j₂ ≠ 2) (g₁ g₂ : Δ.unop ⟶ ⦋n + 2⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (facesE j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (facesE j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂) := by
    have hw_eq : ∀ (Δ : SimplexCategoryᵒᵖ) (j' : Fin (n + 4)) (hj'0 : j' ≠ 0) (hj'2 : j' ≠ 2)
        (g g' : Δ.unop ⟶ ⦋n + 2⦌),
        g ≫ SimplexCategory.δ 0 = g' ≫ SimplexCategory.δ j' →
        w.app Δ (SSet.stdSimplex.objEquiv.symm g) =
          (SSet.stdSimplex.map (SimplexCategory.δ j' ≫ σ00) ≫ f).app Δ
            (SSet.stdSimplex.objEquiv.symm g') := by
      intro Δ j' hj'0 hj'2 g g' hgg
      let k : Fin (n + 3) := ⟨j'.val - 1, by
        have hj0v : j'.val ≠ 0 := fun h ↦ hj'0 (Fin.ext h)
        omega⟩
      have hk_succ : (0 : Fin (n + 4)).succAbove k = j' := by
        apply Fin.ext
        have hj0v : j'.val ≠ 0 := fun h ↦ hj'0 (Fin.ext h)
        simp only [Fin.succAbove_zero, Fin.val_succ, k]
        omega
      have hk_ne1 : k ≠ 1 := by
        intro h1
        have := hk_succ
        rw [h1] at this
        exact hj'2 this.symm
      have hmem : SSet.stdSimplex.objEquiv.symm g ∈
          (Λ[n + 2, (1 : Fin (n + 3))] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj Δ :=
        (SSet.mem_horn_iff_notMem_range (SSet.stdSimplex.objEquiv.symm g) 1).2
          ⟨k, hk_ne1, by
            rintro ⟨a, ha⟩
            have ha' : g.toOrderHom a = k := ha
            have h1 : (g ≫ SimplexCategory.δ 0).toOrderHom a = j' := by
              change (0 : Fin (n + 4)).succAbove (g.toOrderHom a) = j'
              rw [ha']
              exact hk_succ
            rw [hgg] at h1
            exact Fin.succAbove_ne j' (g'.toOrderHom a) h1⟩
      have hw_on_horn := ConcreteCategory.congr_hom (NatTrans.congr_app hw_left Δ)
        ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩
      change w.app Δ (SSet.stdSimplex.objEquiv.symm g) =
        (SSet.stdSimplex.map σ0 ≫ f).app Δ (SSet.stdSimplex.objEquiv.symm g) at hw_on_horn
      rw [hw_on_horn]
      have hσ_eq : g ≫ σ0 = g' ≫ (SimplexCategory.δ j' ≫ σ00) := by
        rw [← hδ0_σ00, ← Category.assoc, hgg, Category.assoc]
      change f.app Δ (SSet.stdSimplex.objEquiv.symm (g ≫ σ0)) =
        f.app Δ (SSet.stdSimplex.objEquiv.symm (g' ≫ (SimplexCategory.δ j' ≫ σ00)))
      rw [hσ_eq]
    intro Δ j₁ h₁ j₂ h₂ g₁ g₂ hgg
    dsimp only [facesE]
    by_cases hj₁0 : j₁ = 0 <;> by_cases hj₂0 : j₂ = 0
    · subst hj₁0; subst hj₂0
      simp only [↓reduceIte]
      have hg : g₁ = g₂ := (cancel_mono (SimplexCategory.δ (0 : Fin (n + 4)))).1 hgg
      rw [hg]
    · subst hj₁0
      simp only [↓reduceIte, hj₂0]
      exact hw_eq Δ j₂ hj₂0 h₂ g₁ g₂ hgg
    · subst hj₂0
      simp only [↓reduceIte, hj₁0]
      exact (hw_eq Δ j₁ hj₁0 h₁ g₂ g₁ hgg.symm).symm
    · simp only [hj₁0, hj₂0, ↓reduceIte]
      have hσ_eq : g₁ ≫ (SimplexCategory.δ j₁ ≫ σ00) = g₂ ≫ (SimplexCategory.δ j₂ ≫ σ00) := by
        calc g₁ ≫ (SimplexCategory.δ j₁ ≫ σ00)
            = (g₁ ≫ SimplexCategory.δ j₁) ≫ σ00 := (Category.assoc _ _ _).symm
          _ = (g₂ ≫ SimplexCategory.δ j₂) ≫ σ00 := by rw [hgg]
          _ = g₂ ≫ (SimplexCategory.δ j₂ ≫ σ00) := Category.assoc _ _ _
      change f.app Δ (SSet.stdSimplex.objEquiv.symm (g₁ ≫ (SimplexCategory.δ j₁ ≫ σ00))) =
        f.app Δ (SSet.stdSimplex.objEquiv.symm (g₂ ≫ (SimplexCategory.δ j₂ ≫ σ00)))
      rw [hσ_eq]
  let hornE : (Λ[n + 3, (2 : Fin (n + 4))] : SSet.{u}) ⟶ E := hornDesc 2 facesE hcompatE
  have hhornE_face : ∀ (j : Fin (n + 4)) (hj : j ≠ 2),
      SSet.horn.ι 2 j hj ≫ hornE = facesE j hj :=
    horn_ι_comp_hornDesc 2 facesE hcompatE
  have hsq_τ : CommSq hornE (SSet.horn (n + 3) (2 : Fin (n + 4))).ι p τ := by
    constructor
    apply horn_hom_ext_ι
    intro j hj
    rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι, hhornE_face j hj]
    dsimp only [facesE]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte]
      exact hw_right
    · simp only [hj0, ↓reduceIte]
      rw [Category.assoc, hτ_face j hj0]
      dsimp only [facesB]
      simp only [hj, ↓reduceIte]
  have hinner2 : HasLiftingProperty (SSet.horn (n + 3) (2 : Fin (n + 4))).ι p :=
    (SSet.innerFibration_iff p).1 inferInstance _
      (SSet.horn_ι_mem_innerHornInclusions
        (by change (0 : Fin (n + 4)).val < (2 : Fin (n + 4)).val; omega)
        (by change (2 : Fin (n + 4)).val < (Fin.last (n + 3)).val; rw [h2v, Fin.val_last]; omega))
  let τLift : (Δ[n + 3] : SSet.{u}) ⟶ E := hsq_τ.lift
  have hτLift_left : (SSet.horn (n + 3) (2 : Fin (n + 4))).ι ≫ τLift = hornE := hsq_τ.fac_left
  have hτLift_right : τLift ≫ p = τ := hsq_τ.fac_right
  have hτLift_face : ∀ (j : Fin (n + 4)) (hj : j ≠ 2),
      SSet.stdSimplex.δ j ≫ τLift = facesE j hj := by
    intro j hj
    rw [← SSet.horn.ι_ι (2 : Fin (n + 4)) j hj, Category.assoc, hτLift_left, hhornE_face j hj]
  -- Step 4: Set `vLift := d_2(τLift)`!
  refine ⟨SSet.stdSimplex.δ (2 : Fin (n + 4)) ≫ τLift, ?_, ?_⟩
  · apply horn_hom_ext_ι
    intro j hj
    simp only [← Category.assoc, SSet.horn.ι_ι]
    by_cases hj1 : j = 1
    · subst hj1
      have hδ12 : SSet.stdSimplex.δ (1 : Fin (n + 3)) ≫ SSet.stdSimplex.δ (2 : Fin (n + 4)) =
          SSet.stdSimplex.δ (1 : Fin (n + 3)) ≫ SSet.stdSimplex.δ (1 : Fin (n + 4)) := by
        change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact SimplexCategory.δ_comp_δ (le_refl (1 : Fin (n + 3)))
      rw [hδ12, Category.assoc, hτLift_face (1 : Fin (n + 4)) h1ne2]
      dsimp only [facesE]
      simp only [h1ne0, ↓reduceIte, hδ1_σ00]
      change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin (n + 3))) ≫ SSet.stdSimplex.map σ0 ≫ f =
        (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin (n + 3))) ≫ SSet.stdSimplex.map σ0) ≫ f
      rw [← Category.assoc]
    · have hj_ge2 : (2 : Fin (n + 3)) ≤ j := by
        change 2 ≤ j.val
        have h0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        have h1 : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
        omega
      have hj_succ_ne0 : j.succ ≠ 0 := Fin.succ_ne_zero j
      have hj_succ_ne2 : j.succ ≠ 2 := by
        intro h2
        have := congrArg Fin.val h2
        rw [Fin.val_succ, h2v] at this
        have : j.val ≥ 2 := hj_ge2
        omega
      have hδj2 : SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ (2 : Fin (n + 4)) =
          SSet.stdSimplex.δ (2 : Fin (n + 3)) ≫ SSet.stdSimplex.δ j.succ := by
        change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact (SimplexCategory.δ_comp_δ hj_ge2).symm
      rw [hδj2, Category.assoc, hτLift_face j.succ hj_succ_ne2]
      dsimp only [facesE]
      simp only [hj_succ_ne0, ↓reduceIte]
      change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin (n + 3))) ≫
          SSet.stdSimplex.map (SimplexCategory.δ j.succ ≫ σ00) ≫ f =
        (SSet.stdSimplex.map (SimplexCategory.δ j) ≫ SSet.stdSimplex.map σ0) ≫ f
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      have hcomp : SimplexCategory.δ (2 : Fin (n + 3)) ≫ SimplexCategory.δ j.succ ≫ σ00 =
          SimplexCategory.δ j ≫ σ0 := by
        have h2cs : (2 : Fin (n + 3)).castSucc = (2 : Fin (n + 4)) := by
          apply Fin.ext
          rw [Fin.val_castSucc, h2v]
          change 2 % (n + 3) = 2
          exact Nat.mod_eq_of_lt (by omega)
        rw [← Category.assoc, SimplexCategory.δ_comp_δ hj_ge2, Category.assoc, h2cs, hδ2_σ00]
      change SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin (n + 3)) ≫
          (SimplexCategory.δ j.succ ≫ SimplexCategory.σ (0 : Fin (n + 3))) ≫
            SimplexCategory.σ (0 : Fin (n + 2))) ≫ f = _
      rw [Category.assoc (SimplexCategory.δ j.succ), hcomp]
  · rw [Category.assoc, hτLift_right, hτ_face (2 : Fin (n + 4)) h2ne0]
    dsimp only [facesB]
    simp only [↓reduceIte]

/-! ### Helper 3: Descending inner-horn prism induction for `Δ[m] ⊗ Δ[1]` (`m ≥ 1`) -/

/-- The `i`-th shuffle `σ_i : ⦋m + 1⦌ ⟶ ⦋m⦌ × ⦋1⦌` (as a map `Δ[m + 1] ⟶ Δ[m] ⊗ Δ[1]`),
sending `a ≤ i` to `(a, 0)` and `a > i` to `(a - 1, 1)`. -/
private def prismShuffle (m : ℕ) (i : Fin (m + 1)) :
    (Δ[m + 1] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let f1 : ⦋m + 1⦌ ⟶ ⦋m⦌ := SimplexCategory.σ i
  let f2 : ⦋m + 1⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun a ↦ if a.val ≤ i.val then 0 else 1, by
        intro a b hab
        change (if a.val ≤ i.val then (0 : Fin 2) else 1) ≤
          (if b.val ≤ i.val then (0 : Fin 2) else 1)
        split_ifs <;> simp_all; omega⟩
  CartesianMonoidalCategory.lift (SSet.stdSimplex.map f1) (SSet.stdSimplex.map f2)

/-- The `r`-th diagonal slice `τ_r : Δ[m] ⟶ Δ[m] ⊗ Δ[1]` (`0 ≤ r ≤ m + 1`), sending `a < r` to
`(a, 0)` and `a ≥ r` to `(a, 1)`. -/
private def prismSlice (m r : ℕ) :
    (Δ[m] : SSet.{u}) ⟶ (Δ[m] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) :=
  let f2 : ⦋m⦌ ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun a ↦ if a.val < r then 0 else 1, by
        intro a b hab
        change (if a.val < r then (0 : Fin 2) else 1) ≤
          (if b.val < r then (0 : Fin 2) else 1)
        split_ifs <;> simp_all; omega⟩
  CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u})) (SSet.stdSimplex.map f2)

private lemma prismSlice_zero_eq (m : ℕ) :
    prismSlice.{u} m 0 =
      CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋1⦌ 1)) := by
  dsimp only [prismSlice]
  congr 2

private lemma prismSlice_succ_eq (m : ℕ) :
    prismSlice.{u} m (m + 1) =
      CartesianMonoidalCategory.lift (𝟙 (Δ[m] : SSet.{u}))
        (SSet.stdSimplex.map (SimplexCategory.const ⦋m⦌ ⦋1⦌ 0)) := by
  dsimp only [prismSlice]
  congr 2
  ext a
  change (if a.val < m + 1 then (0 : Fin 2) else 1).val = (0 : Fin 2).val
  have hlt : a.val < m + 1 := a.isLt
  simp [hlt]

private lemma δ_castSucc_comp_prismShuffle (m : ℕ) (i : Fin (m + 1)) :
    SSet.stdSimplex.δ i.castSucc ≫ prismShuffle.{u} m i = prismSlice.{u} m i.val := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [prismShuffle, prismSlice, Category.assoc, CartesianMonoidalCategory.lift_fst]
    change SSet.stdSimplex.map (SimplexCategory.δ i.castSucc) ≫ SSet.stdSimplex.map (SimplexCategory.σ i) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_self,
      CategoryTheory.Functor.map_id]
  · simp only [prismShuffle, prismSlice, Category.assoc, CartesianMonoidalCategory.lift_snd]
    change SSet.stdSimplex.map (SimplexCategory.δ i.castSucc) ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    ext a
    change (if (i.castSucc.succAbove a).val ≤ i.val then (0 : Fin 2) else 1).val =
      (if a.val < i.val then (0 : Fin 2) else 1).val
    rw [fin_succAbove_val, Fin.val_castSucc]
    split_ifs <;> omega

private lemma δ_succ_comp_prismShuffle (m : ℕ) (i : Fin (m + 1)) :
    SSet.stdSimplex.δ i.succ ≫ prismShuffle.{u} m i = prismSlice.{u} m (i.val + 1) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [prismShuffle, prismSlice, Category.assoc, CartesianMonoidalCategory.lift_fst]
    change SSet.stdSimplex.map (SimplexCategory.δ i.succ) ≫ SSet.stdSimplex.map (SimplexCategory.σ i) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_succ,
      CategoryTheory.Functor.map_id]
  · simp only [prismShuffle, prismSlice, Category.assoc, CartesianMonoidalCategory.lift_snd]
    change SSet.stdSimplex.map (SimplexCategory.δ i.succ) ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    ext a
    change (if (i.succ.succAbove a).val ≤ i.val then (0 : Fin 2) else 1).val =
      (if a.val < i.val + 1 then (0 : Fin 2) else 1).val
    rw [fin_succAbove_val, Fin.val_succ]
    split_ifs <;> omega

/-- For `j ≠ i.castSucc` and `j ≠ i.succ`, `SimplexCategory.δ j ≫ SimplexCategory.σ i` misses a
vertex of `⦋m⦌`, hence factors through `∂Δ[m]`. -/
private lemma δ_comp_σ_mem_boundary {m : ℕ} (i : Fin (m + 1)) (j : Fin (m + 2))
    (hj1 : j ≠ i.castSucc) (hj2 : j ≠ i.succ) (Δ : SimplexCategoryᵒᵖ) (g : Δ.unop ⟶ ⦋m⦌) :
    SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ j ≫ SimplexCategory.σ i) ∈
      (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj Δ := by
  rw [SSet.mem_boundary_iff_notMem_range]
  by_cases hlt : j.val < i.val
  · refine ⟨⟨j.val, by omega⟩, ?_⟩
    rintro ⟨a, ha⟩
    have hv : (i.predAbove (j.succAbove (g.toOrderHom a))).val = j.val :=
      congrArg Fin.val ha
    rw [fin_predAbove_val, fin_succAbove_val] at hv
    split_ifs at hv <;> omega
  · have hgt : i.val + 1 < j.val := by
      have h1 : j.val ≠ i.val := fun h ↦ hj1 (Fin.ext h)
      have h2 : j.val ≠ i.val + 1 := fun h ↦ hj2 (Fin.ext h)
      omega
    refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
    rintro ⟨a, ha⟩
    have hv : (i.predAbove (j.succAbove (g.toOrderHom a))).val = j.val - 1 :=
      congrArg Fin.val ha
    rw [fin_predAbove_val, fin_succAbove_val] at hv
    split_ifs at hv <;> omega

/-- One descending inner-horn step of the prism `Δ[n + 1] ⊗ Δ[1]` (`1 ≤ i ≤ n + 1`): given a lift
`f_next : Δ[n + 1] ⟶ E` of `prismSlice (n + 1) (i + 1) ≫ K'` agreeing with `fX` on `∂Δ[n + 1]`,
produce a lift `f_curr : Δ[n + 1] ⟶ E` of `prismSlice (n + 1) i ≫ K'` agreeing with `fX` on
`∂Δ[n + 1]`. -/
private lemma innerPrismStep_lift
    {E B : SSet.{u}} (p : E ⟶ B) [SSet.InnerFibration p]
    {n : ℕ} (i : Fin (n + 2)) (hi0 : 0 < i.val)
    (fX : (SSet.boundary.{u} (n + 1) : SSet.{u}) ⟶ E)
    (K' : (Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (hKbd : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj Δ)
      (hx : x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ)
      (t : (Δ[1] : SSet.{u}).obj Δ),
      K'.app Δ (x, t) = (fX ≫ p).app Δ ⟨x, hx⟩)
    (f_next : (Δ[n + 1] : SSet.{u}) ⟶ E)
    (hf_bd : (SSet.boundary.{u} (n + 1)).ι ≫ f_next = fX)
    (hf_p : f_next ≫ p = prismSlice.{u} (n + 1) (i.val + 1) ≫ K') :
    ∃ f_curr : (Δ[n + 1] : SSet.{u}) ⟶ E,
      (SSet.boundary.{u} (n + 1)).ι ≫ f_curr = fX ∧
      f_curr ≫ p = prismSlice.{u} (n + 1) i.val ≫ K' := by
  let bdFactor : ∀ (j : Fin (n + 3)), j ≠ i.castSucc → j ≠ i.succ →
      ((Δ[n + 1] : SSet.{u}) ⟶ (SSet.boundary.{u} (n + 1) : SSet.{u})) := fun j hj1 hj2 ↦
    SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.δ j ≫ SimplexCategory.σ i)) (by
      rintro Δ _ ⟨x, rfl⟩
      exact δ_comp_σ_mem_boundary i j hj1 hj2 Δ (SSet.stdSimplex.objEquiv x))
  let faces : ∀ j : Fin (n + 3), j ≠ i.castSucc → ((Δ[n + 1] : SSet.{u}) ⟶ E) := fun j hj1 ↦
    if hj2 : j = i.succ then f_next
    else bdFactor j hj1 hj2 ≫ fX
  have hcompat : ∀ (Δ : SimplexCategoryᵒᵖ) (j₁ : Fin (n + 3)) (h₁ : j₁ ≠ i.castSucc)
      (j₂ : Fin (n + 3)) (h₂ : j₂ ≠ i.castSucc) (g₁ g₂ : Δ.unop ⟶ ⦋n + 1⦌),
      g₁ ≫ SimplexCategory.δ j₁ = g₂ ≫ SimplexCategory.δ j₂ →
      (faces j₁ h₁).app Δ (SSet.stdSimplex.objEquiv.symm g₁) =
        (faces j₂ h₂).app Δ (SSet.stdSimplex.objEquiv.symm g₂) := by
    have hnext_eq : ∀ (Δ : SimplexCategoryᵒᵖ) (j' : Fin (n + 3))
        (hj'1 : j' ≠ i.castSucc) (hj'2 : j' ≠ i.succ)
        (g g' : Δ.unop ⟶ ⦋n + 1⦌),
        g ≫ SimplexCategory.δ i.succ = g' ≫ SimplexCategory.δ j' →
        f_next.app Δ (SSet.stdSimplex.objEquiv.symm g) =
          (bdFactor j' hj'1 hj'2 ≫ fX).app Δ (SSet.stdSimplex.objEquiv.symm g') := by
      intro Δ j' hj'1 hj'2 g g' hgg
      have hg_eq : g = g' ≫ SimplexCategory.δ j' ≫ SimplexCategory.σ i := by
        calc
          g = g ≫ (SimplexCategory.δ i.succ ≫ SimplexCategory.σ i) := by
            rw [SimplexCategory.δ_comp_σ_succ, Category.comp_id]
          _ = (g ≫ SimplexCategory.δ i.succ) ≫ SimplexCategory.σ i := by rw [Category.assoc]
          _ = (g' ≫ SimplexCategory.δ j') ≫ SimplexCategory.σ i := by rw [hgg]
          _ = g' ≫ SimplexCategory.δ j' ≫ SimplexCategory.σ i := by rw [Category.assoc]
      have hmem : SSet.stdSimplex.objEquiv.symm g ∈
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ := by
        rw [hg_eq]
        exact δ_comp_σ_mem_boundary i j' hj'1 hj'2 Δ g'
      have hf := ConcreteCategory.congr_hom (NatTrans.congr_app hf_bd Δ)
        ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩
      change f_next.app Δ (SSet.stdSimplex.objEquiv.symm g) =
        fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩ at hf
      rw [hf]
      change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm g, hmem⟩ =
        fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm (g' ≫ SimplexCategory.δ j' ≫ SimplexCategory.σ i), _⟩
      congr 1
      apply Subtype.ext
      exact congrArg SSet.stdSimplex.objEquiv.symm hg_eq
    intro Δ j₁ h₁ j₂ h₂ g₁ g₂ hgg
    dsimp only [faces]
    by_cases hj₁2 : j₁ = i.succ <;> by_cases hj₂2 : j₂ = i.succ
    · subst hj₁2; subst hj₂2
      simp only [↓reduceDIte]
      have hg : g₁ = g₂ := (cancel_mono (SimplexCategory.δ i.succ)).1 hgg
      rw [hg]
    · subst hj₁2
      simp only [↓reduceDIte, hj₂2]
      exact hnext_eq Δ j₂ h₂ hj₂2 g₁ g₂ hgg
    · subst hj₂2
      simp only [↓reduceDIte, hj₁2]
      exact (hnext_eq Δ j₁ h₁ hj₁2 g₂ g₁ hgg.symm).symm
    · simp only [hj₁2, hj₂2, ↓reduceDIte]
      have hσ : g₁ ≫ SimplexCategory.δ j₁ ≫ SimplexCategory.σ i =
          g₂ ≫ SimplexCategory.δ j₂ ≫ SimplexCategory.σ i := by
        rw [← Category.assoc, ← Category.assoc, hgg]
      change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm (g₁ ≫ SimplexCategory.δ j₁ ≫ SimplexCategory.σ i), _⟩ =
        fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm (g₂ ≫ SimplexCategory.δ j₂ ≫ SimplexCategory.σ i), _⟩
      congr 1
      apply Subtype.ext
      exact congrArg SSet.stdSimplex.objEquiv.symm hσ
  let hornMap : (Λ[n + 2, i.castSucc] : SSet.{u}) ⟶ E := hornDesc i.castSucc faces hcompat
  have hhorn_face : ∀ (j : Fin (n + 3)) (hj : j ≠ i.castSucc),
      SSet.horn.ι i.castSucc j hj ≫ hornMap = faces j hj :=
    horn_ι_comp_hornDesc i.castSucc faces hcompat
  have hsq : CommSq hornMap (SSet.horn (n + 2) i.castSucc).ι p (prismShuffle.{u} (n + 1) i ≫ K') := by
    constructor
    apply horn_hom_ext_ι
    intro j hj
    rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι, hhorn_face j hj]
    dsimp only [faces]
    by_cases hj2 : j = i.succ
    · subst hj2
      simp only [↓reduceDIte]
      rw [hf_p, ← δ_succ_comp_prismShuffle (n + 1) i, Category.assoc]
    · simp only [hj2, ↓reduceDIte]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      have hmem := δ_comp_σ_mem_boundary i j hj hj2 Δ (SSet.stdSimplex.objEquiv x)
      have hval := hKbd Δ
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.δ j ≫ SimplexCategory.σ i))
        hmem
        (((SSet.stdSimplex.δ j ≫ prismShuffle.{u} (n + 1) i).app Δ x).2)
      exact hval.symm
  have hinner : HasLiftingProperty (SSet.horn (n + 2) i.castSucc).ι p :=
    (SSet.innerFibration_iff p).1 inferInstance _
      (SSet.horn_ι_mem_innerHornInclusions
        (by change (0 : Fin (n + 3)).val < i.castSucc.val; simpa using hi0)
        (by change i.castSucc.val < (Fin.last (n + 2)).val; simp [i.isLt]))
  let L : (Δ[n + 2] : SSet.{u}) ⟶ E := hsq.lift
  have hL_left : (SSet.horn (n + 2) i.castSucc).ι ≫ L = hornMap := hsq.fac_left
  have hL_right : L ≫ p = prismShuffle.{u} (n + 1) i ≫ K' := hsq.fac_right
  have hL_face : ∀ (j : Fin (n + 3)) (hj : j ≠ i.castSucc),
      SSet.stdSimplex.δ j ≫ L = faces j hj := by
    intro j hj
    rw [← SSet.horn.ι_ι i.castSucc j hj, Category.assoc, hL_left, hhorn_face j hj]
  refine ⟨SSet.stdSimplex.δ i.castSucc ≫ L, ?_, ?_⟩
  · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    obtain ⟨g, hg⟩ := exists_factor_thru_δ r (SSet.stdSimplex.objEquiv x.1) hr
    have hgx : SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r) = x.1 := by
      rw [hg, Equiv.symm_apply_apply]
    change (SSet.stdSimplex.δ i.castSucc ≫ L).app Δ x.1 = fX.app Δ x
    rw [← hgx]
    by_cases hri : r = i
    · subst hri
      have hδ : g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.castSucc =
          g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.succ := by
        congr 1
        exact (SimplexCategory.δ_comp_δ (le_refl r)).symm
      have h1 : (SSet.stdSimplex.δ r.castSucc ≫ L).app Δ
            (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r)) =
          (SSet.stdSimplex.δ r.succ ≫ L).app Δ
            (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r)) := by
        change L.app Δ (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.castSucc)) =
          L.app Δ (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ r.succ))
        rw [hδ]
      rw [h1, hL_face r.succ (by
        intro h; have := congrArg Fin.val h; simp at this)]
      dsimp only [faces]
      simp only [↓reduceDIte]
      rw [hgx]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf_bd Δ) x
    · by_cases hrlt : r < i
      · let iPred : Fin (n + 2) := ⟨i.val - 1, by omega⟩
        have hiPred_succ : iPred.succ = i.castSucc := by
          apply Fin.ext; simp [iPred]; omega
        have hδ : SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc =
            SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc := by
          rw [← hiPred_succ]
          exact SimplexCategory.δ_comp_δ (i := r) (j := iPred)
            (by
              change r.val ≤ i.val - 1
              have : r.val < i.val := hrlt
              omega)
        have hr_ne1 : r.castSucc ≠ i.castSucc := by
          intro h; exact hri (Fin.castSucc_injective _ h)
        have hr_ne2 : r.castSucc ≠ i.succ := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this
          have : r.val < i.val := hrlt; omega
        change L.app Δ (SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc)) = fX.app Δ x
        rw [hδ]
        change (SSet.stdSimplex.δ r.castSucc ≫ L).app Δ
          (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ iPred)) = fX.app Δ x
        rw [hL_face r.castSucc hr_ne1]
        dsimp only [faces]
        simp only [hr_ne2, ↓reduceDIte]
        have hback : g ≫ SimplexCategory.δ iPred ≫
            SimplexCategory.δ r.castSucc ≫ SimplexCategory.σ i = g ≫ SimplexCategory.δ r := by
          calc g ≫ SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc ≫ SimplexCategory.σ i
              = g ≫ (SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc) ≫ SimplexCategory.σ i := by
                simp only [Category.assoc]
            _ = g ≫ (SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc) ≫ SimplexCategory.σ i := by
                rw [← hδ]
            _ = g ≫ SimplexCategory.δ r := by
                rw [Category.assoc, SimplexCategory.δ_comp_σ_self, Category.comp_id]
        change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ iPred ≫ SimplexCategory.δ r.castSucc ≫ SimplexCategory.σ i), _⟩ =
          fX.app Δ x
        congr 1
        apply Subtype.ext
        exact (congrArg SSet.stdSimplex.objEquiv.symm hback).trans hgx
      · have hrgt : i < r := lt_of_le_of_ne (le_of_not_gt hrlt) (Ne.symm hri)
        have hδ : SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc =
            SimplexCategory.δ i ≫ SimplexCategory.δ r.succ :=
          (SimplexCategory.δ_comp_δ (le_of_lt hrgt)).symm
        have hr_ne1 : r.succ ≠ i.castSucc := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_castSucc] at this
          have : i.val < r.val := hrgt; omega
        have hr_ne2 : r.succ ≠ i.succ := by
          intro h; exact hri (Fin.succ_injective _ h)
        change L.app Δ (SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc)) = fX.app Δ x
        rw [hδ]
        change (SSet.stdSimplex.δ r.succ ≫ L).app Δ
          (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ i)) = fX.app Δ x
        rw [hL_face r.succ hr_ne1]
        dsimp only [faces]
        simp only [hr_ne2, ↓reduceDIte]
        have hback : g ≫ SimplexCategory.δ i ≫ SimplexCategory.δ r.succ ≫ SimplexCategory.σ i =
            g ≫ SimplexCategory.δ r := by
          calc g ≫ SimplexCategory.δ i ≫ SimplexCategory.δ r.succ ≫ SimplexCategory.σ i
              = g ≫ (SimplexCategory.δ i ≫ SimplexCategory.δ r.succ) ≫ SimplexCategory.σ i := by
                simp only [Category.assoc]
            _ = g ≫ (SimplexCategory.δ r ≫ SimplexCategory.δ i.castSucc) ≫ SimplexCategory.σ i := by
                rw [← hδ]
            _ = g ≫ SimplexCategory.δ r := by
                rw [Category.assoc, SimplexCategory.δ_comp_σ_self, Category.comp_id]
        change fX.app Δ ⟨SSet.stdSimplex.objEquiv.symm
          (g ≫ SimplexCategory.δ i ≫ SimplexCategory.δ r.succ ≫ SimplexCategory.σ i), _⟩ =
          fX.app Δ x
        congr 1
        apply Subtype.ext
        exact (congrArg SSet.stdSimplex.objEquiv.symm hback).trans hgx
  · rw [Category.assoc, hL_right, ← Category.assoc, δ_castSucc_comp_prismShuffle (n + 1) i]

/-! ### Part 1 Main Theorems: Acyclic `QCatIsofibration` = Trivial Fibration -/

/-- `m = 0`: Every acyclic `QCatIsofibration` between quasicategories is surjective on vertices
(has the right lifting property against `∂Δ[0] ↪ Δ[0]`). -/
theorem hasLiftingProperty_boundary_zero_of_qcatIsofibration_and_isBicategoricalEquivalence
    {E B : SSet.QCat.{u}} (p : E ⟶ B)
    (hp_iso : QCatIsofibration p.hom) (hp_eq : IsBicategoricalEquivalence p) :
    HasLiftingProperty (SSet.boundary.{u} 0).ι p.hom := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory B.obj := B.property
  constructor
  intro u v _
  let b : B.obj _⦋0⦌ := SSet.yonedaEquiv v
  let e_eq := hp_eq.choose
  have he_eq : e_eq.hom = p := hp_eq.choose_spec
  let e₀ : E.obj _⦋0⦌ := e_eq.inv.hom.app (op ⦋0⦌) b
  let ε := internalHomEdgeOfTwoIso e_eq.counit
  have hε : EdgeIsEquivalence ε := internalHomEdgeOfTwoIso_isEquivalence e_eq.counit
  let eB : SSet.Edge (p.hom.app (op ⦋0⦌) e₀) b :=
    SSet.Edge.castEndpoints
      (by
        change p.hom.app (op ⦋0⦌) e₀ = (e_eq.inv ≫ e_eq.hom).hom.app (op ⦋0⦌) b
        rw [he_eq]; rfl)
      rfl
      (internalHomEdgeApp ε b)
  have heB : EdgeIsEquivalence eB :=
    (internalHomEdgeApp_isEquivalence ε hε b).castEndpoints _ _
  obtain ⟨J_B, _, hJ_0, hJ_1⟩ := equivalenceIntervalExtension_of_edgeIsEquivalence eB heB
  have : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} p.hom := hp_iso.liftEquivInterval
  have hsq : CommSq (SSet.yonedaEquiv.symm e₀) equivalenceIntervalZeroInclusion.{u} p.hom J_B := by
    constructor
    rw [hJ_0]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let J_E : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E.obj := hsq.lift
  refine ⟨⟨{ l := equivalenceIntervalOneInclusion.{u} ≫ J_E, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    exfalso
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    exact hj ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩
  · rw [Category.assoc, hsq.fac_right, hJ_1]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv v

/-- `m = n + 1 ≥ 1`: Every acyclic `QCatIsofibration` between quasicategories has the right
lifting property against `∂Δ[n + 1] ↪ Δ[n + 1]`. -/
theorem hasLiftingProperty_boundary_succ_of_qcatIsofibration_and_isBicategoricalEquivalence
    {E B : SSet.QCat.{u}} (p : E ⟶ B)
    (hp_iso : QCatIsofibration p.hom) (hp_eq : IsBicategoricalEquivalence p) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} (n + 1)).ι p.hom := by
  have : SSet.Quasicategory E.obj := E.property
  have : SSet.Quasicategory B.obj := B.property
  have : SSet.InnerFibration p.hom := hp_iso.innerFibration
  constructor
  intro fX g₀ sq
  obtain ⟨lX, K, hlX, hK0, hK1, hKbd⟩ :=
    relativeHomotopyLift_of_isBicategoricalEquivalence p hp_eq (n + 1) fX g₀ sq.w
  let K' : (Δ[n + 1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B.obj :=
    (β_ (Δ[n + 1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫ MonoidalClosed.uncurry K
  have hK'_slice_top : prismSlice.{u} (n + 1) (n + 2) ≫ K' = lX ≫ p.hom := by
    rw [prismSlice_succ_eq]
    rw [← hK0]
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    dsimp only [K', internalHomEdgeEval₀, internalHomEvaluationAtVertex]
    change (MonoidalClosed.uncurry K).app Δ
        ((SSet.stdSimplex.map (SimplexCategory.const ⦋n + 1⦌ ⦋1⦌ 0)).app Δ x, x) =
      (MonoidalClosed.uncurry K).app Δ
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app Δ PUnit.unit, x)
    congr 1
  have hK'_slice_bot : prismSlice.{u} (n + 1) 0 ≫ K' = g₀ := by
    rw [prismSlice_zero_eq]
    rw [← hK1]
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    dsimp only [K', internalHomEdgeEval₁, internalHomEvaluationAtVertex]
    change (MonoidalClosed.uncurry K).app Δ
        ((SSet.stdSimplex.map (SimplexCategory.const ⦋n + 1⦌ ⦋1⦌ 1)).app Δ x, x) =
      (MonoidalClosed.uncurry K).app Δ
        (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app Δ PUnit.unit, x)
    congr 1
  have hK'_bd : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (Δ[n + 1] : SSet.{u}).obj Δ)
      (hx : x ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj Δ)
      (t : (Δ[1] : SSet.{u}).obj Δ),
      K'.app Δ (x, t) = (fX ≫ p.hom).app Δ ⟨x, hx⟩ := by
    intro Δ x hx t
    have h1 := congrArg MonoidalClosed.uncurry hKbd
    rw [MonoidalClosed.uncurry_natural_left] at h1
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app h1 Δ)
      ((t, ⟨x, hx⟩) : ((Δ[1] : SSet.{u}) ⊗ (SSet.boundary.{u} (n + 1) : SSet.{u})).obj Δ)
    change (MonoidalClosed.uncurry K).app Δ (t, x) =
      (MonoidalClosed.uncurry (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (fX ≫ p.hom))).app
        Δ (t, ⟨x, hx⟩) at hpt
    rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry] at hpt
    exact hpt
  -- Descending induction from `r = n + 2` down to `r = 1`:
  have hdesc : ∀ k : ℕ, k ≤ n + 1 →
      ∃ f : (Δ[n + 1] : SSet.{u}) ⟶ E.obj,
        (SSet.boundary.{u} (n + 1)).ι ≫ f = fX ∧
        f ≫ p.hom = prismSlice.{u} (n + 1) (n + 2 - k) ≫ K' := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨lX, hlX, hK'_slice_top.symm⟩
    | succ k ih =>
      obtain ⟨f_next, hf_bd, hf_p⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin (n + 2) := ⟨n + 1 - k, by omega⟩
      have hidx_pos : 0 < idx.val := by change 0 < n + 1 - k; omega
      have hidx_succ : idx.val + 1 = n + 2 - k := by change (n + 1 - k) + 1 = n + 2 - k; omega
      have hidx_val : idx.val = n + 2 - (k + 1) := by change n + 1 - k = n + 2 - (k + 1); omega
      rw [← hidx_succ] at hf_p
      obtain ⟨f_curr, hfc_bd, hfc_p⟩ :=
        innerPrismStep_lift p.hom idx hidx_pos fX K' hK'_bd f_next hf_bd hf_p
      rw [hidx_val] at hfc_p
      exact ⟨f_curr, hfc_bd, hfc_p⟩
  obtain ⟨f₁, hf₁_bd, hf₁_p⟩ := hdesc (n + 1) (le_refl (n + 1))
  have hsub1 : n + 2 - (n + 1) = 1 := by omega
  rw [hsub1] at hf₁_p
  -- Final step: lift `v := prismShuffle (n + 1) 0 ≫ K'` along `p.hom` via `degenerateLeftOuterHorn_lift`!
  let v : (Δ[n + 2] : SSet.{u}) ⟶ B.obj := prismShuffle.{u} (n + 1) (0 : Fin (n + 2)) ≫ K'
  have hv_comm : (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫ v =
      (SSet.horn (n + 2) (0 : Fin (n + 3))).ι ≫
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2))) ≫ f₁ ≫ p.hom := by
    apply horn_hom_ext_ι
    intro j hj
    rw [← Category.assoc, ← Category.assoc, SSet.horn.ι_ι]
    by_cases hj1 : j = 1
    · subst hj1
      have hδ1 := δ_succ_comp_prismShuffle.{u} (n + 1) (0 : Fin (n + 2))
      change (SSet.stdSimplex.δ (1 : Fin (n + 3)) ≫ prismShuffle.{u} (n + 1) 0) ≫ K' =
        (SSet.stdSimplex.δ (1 : Fin (n + 3)) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2)))) ≫ f₁ ≫ p.hom
      change (SSet.stdSimplex.δ (0 : Fin (n + 2)).succ ≫ prismShuffle.{u} (n + 1) 0) ≫ K' =
        (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2)).succ) ≫
          SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2)))) ≫ f₁ ≫ p.hom
      rw [hδ1, ← CategoryTheory.Functor.map_comp, SimplexCategory.δ_comp_σ_succ,
        CategoryTheory.Functor.map_id, Category.id_comp]
      exact hf₁_p.symm
    · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
      have hmem := δ_comp_σ_mem_boundary (0 : Fin (n + 2)) j hj hj1 Δ (SSet.stdSimplex.objEquiv x)
      have h1 := hK'_bd Δ
        (SSet.stdSimplex.objEquiv.symm
          (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin (n + 2))))
        hmem
        (((SSet.stdSimplex.δ j ≫ prismShuffle.{u} (n + 1) 0).app Δ x).2)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hf₁_bd Δ)
        ⟨SSet.stdSimplex.objEquiv.symm
          (SSet.stdSimplex.objEquiv x ≫ SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin (n + 2))),
          hmem⟩
      have h3 := congrArg (p.hom.app Δ) h2
      exact h1.trans h3.symm
  obtain ⟨vLift, hvLift_horn, hvLift_p⟩ := degenerateLeftOuterHorn_lift p.hom n f₁ v hv_comm
  refine ⟨⟨{ l := SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ vLift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
    obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    obtain ⟨g, hg⟩ := exists_factor_thru_δ r (SSet.stdSimplex.objEquiv x.1) hr
    have hgx : SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ r) = x.1 := by
      rw [hg, Equiv.symm_apply_apply]
    change (SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ vLift).app Δ x.1 = fX.app Δ x
    rw [← hgx]
    have hδ0r : SimplexCategory.δ r ≫ SimplexCategory.δ (0 : Fin (n + 3)) =
        SimplexCategory.δ (0 : Fin (n + 2)) ≫ SimplexCategory.δ r.succ :=
      (SimplexCategory.δ_comp_δ (Fin.zero_le r)).symm
    have hvLift_face : SSet.stdSimplex.δ r.succ ≫ vLift =
        SSet.stdSimplex.δ r.succ ≫ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 2))) ≫ f₁ := by
      have h := congrArg (SSet.horn.ι (0 : Fin (n + 3)) r.succ (Fin.succ_ne_zero r) ≫ ·) hvLift_horn
      simpa only [← Category.assoc, SSet.horn.ι_ι] using h
    change vLift.app Δ (SSet.stdSimplex.objEquiv.symm
      (g ≫ SimplexCategory.δ r ≫ SimplexCategory.δ (0 : Fin (n + 3)))) = fX.app Δ x
    rw [hδ0r]
    change (SSet.stdSimplex.δ r.succ ≫ vLift).app Δ
      (SSet.stdSimplex.objEquiv.symm (g ≫ SimplexCategory.δ (0 : Fin (n + 2)))) = fX.app Δ x
    rw [hvLift_face]
    have hback : g ≫ SimplexCategory.δ (0 : Fin (n + 2)) ≫
        SimplexCategory.δ r.succ ≫ SimplexCategory.σ (0 : Fin (n + 2)) = g ≫ SimplexCategory.δ r := by
      calc g ≫ SimplexCategory.δ (0 : Fin (n + 2)) ≫
            SimplexCategory.δ r.succ ≫ SimplexCategory.σ (0 : Fin (n + 2))
          = g ≫ (SimplexCategory.δ (0 : Fin (n + 2)) ≫ SimplexCategory.δ r.succ) ≫
              SimplexCategory.σ (0 : Fin (n + 2)) := by simp only [Category.assoc]
        _ = g ≫ (SimplexCategory.δ r ≫ SimplexCategory.δ (0 : Fin (n + 3))) ≫
              SimplexCategory.σ (0 : Fin (n + 2)) := by rw [← hδ0r]
        _ = g ≫ SimplexCategory.δ r := by
              rw [Category.assoc]
              change g ≫ SimplexCategory.δ r ≫
                (SimplexCategory.δ (0 : Fin (n + 2)).castSucc ≫ SimplexCategory.σ (0 : Fin (n + 2))) = _
              rw [SimplexCategory.δ_comp_σ_self, Category.comp_id]
    change f₁.app Δ (SSet.stdSimplex.objEquiv.symm
      (g ≫ SimplexCategory.δ (0 : Fin (n + 2)) ≫
        SimplexCategory.δ r.succ ≫ SimplexCategory.σ (0 : Fin (n + 2)))) = fX.app Δ x
    rw [hback, hgx]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf₁_bd Δ) x
  · rw [Category.assoc, hvLift_p]
    change (SSet.stdSimplex.δ (0 : Fin (n + 2)).castSucc ≫ prismShuffle.{u} (n + 1) 0) ≫ K' = g₀
    rw [δ_castSucc_comp_prismShuffle (n + 1) (0 : Fin (n + 2))]
    exact hK'_slice_bot

/-- **Joyal's Acyclic-Isofibration = Trivial-Fibration Theorem**: Every `QCatIsofibration`
`p : E ⟶ B` in `SSet.QCat.{u}` that is a bicategorical equivalence has the right lifting property
against all monomorphisms in `SSet.{u}`. -/
theorem monomorphisms_rlp_of_qcatIsofibration_and_isBicategoricalEquivalence
    {E B : SSet.QCat.{u}} (p : E ⟶ B)
    (hp_iso : QCatIsofibration p.hom) (hp_eq : IsBicategoricalEquivalence p) :
    (monomorphisms SSet.{u}).rlp p.hom := by
  apply markedRestricted_mem_monomorphisms_rlp
  intro m
  cases m with
  | zero =>
    exact hasLiftingProperty_boundary_zero_of_qcatIsofibration_and_isBicategoricalEquivalence
      p hp_iso hp_eq
  | succ n =>
    exact hasLiftingProperty_boundary_succ_of_qcatIsofibration_and_isBicategoricalEquivalence
      p hp_iso hp_eq n

end AcyclicQCatIsofibrationTrivial

/-!
## Section 2: Equivalence-Path-Space Factorization & Tower Functoriality
-/

section QCatEquivPathSpaceFactorization

/-- Evaluation at vertex `1` of the free-living isomorphism `nerve EquivalenceInterval`:
`Q^J ⟶ Q`. -/
def equivalenceIntervalEval₁ (Q : SSet.{u}) :
    (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q ⟶ Q :=
  (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q ≫ internalHomEdgeEval₁ Q

/-- Constant equivalence-path map `Q ⟶ Q^J`. -/
def equivalenceIntervalConst (Q : SSet.{u}) :
    Q ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q :=
  constantInternalHomFamily (A := CategoryTheory.nerve EquivalenceInterval.{u}) (𝟙 Q)

private lemma equivalenceIntervalEval₀_eq_pre_comp (Q : SSet.{u}) :
    equivalenceIntervalEval₀ Q =
      (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q ≫ internalHomEdgeEval₀ Q := by
  dsimp only [equivalenceIntervalEval₀, equivEdgeEval₀]
  rw [← Category.assoc,
    equivalenceIntervalRestrictionToEquivalenceEdges_comp_inclusion Q]
  rfl

lemma equivalenceIntervalConst_comp_eval₀ (Q : SSet.{u}) :
    equivalenceIntervalConst Q ≫ equivalenceIntervalEval₀ Q = 𝟙 Q := by
  rw [equivalenceIntervalEval₀_eq_pre_comp]
  have hpre : equivalenceIntervalConst Q ≫ (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (𝟙 Q) := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [equivalenceIntervalConst, constantInternalHomFamily]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rfl
  rw [← Category.assoc, hpre]
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
  change (MonoidalClosed.uncurry (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (𝟙 Q))).app
      Δ (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app Δ PUnit.unit, x) = x
  rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry]
  rfl

lemma equivalenceIntervalConst_comp_eval₁ (Q : SSet.{u}) :
    equivalenceIntervalConst Q ≫ equivalenceIntervalEval₁ Q = 𝟙 Q := by
  dsimp only [equivalenceIntervalEval₁]
  have hpre : equivalenceIntervalConst Q ≫ (MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q =
      constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (𝟙 Q) := by
    apply MonoidalClosed.uncurry_injective
    dsimp only [equivalenceIntervalConst, constantInternalHomFamily]
    rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    rfl
  rw [← Category.assoc, hpre]
  apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro x
  change (MonoidalClosed.uncurry (constantInternalHomFamily (A := (Δ[1] : SSet.{u})) (𝟙 Q))).app
      Δ (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app Δ PUnit.unit, x) = x
  rw [constantInternalHomFamily, MonoidalClosed.uncurry_curry]
  rfl

/-- `equivalenceIntervalZeroInclusion : Δ[0] ⟶ nerve EquivalenceInterval` is a monomorphism. -/
instance mono_equivalenceIntervalZeroInclusion :
    Mono equivalenceIntervalZeroInclusion.{u} := by
  have : ∀ Δ, Mono (equivalenceIntervalZeroInclusion.{u}.app Δ) := fun Δ ↦ by
    rw [CategoryTheory.mono_iff_injective]
    intro x y _
    apply SSet.stdSimplex.ext
    intro i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  exact NatTrans.mono_of_mono_app _

/-- `equivalenceIntervalInclusion : Δ[1] ⟶ nerve EquivalenceInterval` is a monomorphism. -/
instance mono_equivalenceIntervalInclusion :
    Mono equivalenceIntervalInclusion.{u} := by
  have : ∀ Δ, Mono (equivalenceIntervalInclusion.{u}.app Δ) := fun Δ ↦ by
    rw [CategoryTheory.mono_iff_injective]
    intro x y hxy
    apply SSet.stdSimplex.ext
    intro i
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    have hobj : ((CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge).obj
          ((SSet.stdSimplex.objEquiv x).toOrderHom i) =
        ((CategoryTheory.nerve.edgeMk equivalenceIntervalForward.{u}).edge).obj
          ((SSet.stdSimplex.objEquiv y).toOrderHom i) :=
      congrArg (fun τ ↦ τ.obj i) hxy
    rcases h2 ((SSet.stdSimplex.objEquiv x).toOrderHom i) with hx | hx <;>
      rcases h2 ((SSet.stdSimplex.objEquiv y).toOrderHom i) with hy | hy
    · exact hx.trans hy.symm
    · rw [hx, hy] at hobj; exact absurd hobj (by intro h; cases h)
    · rw [hx, hy] at hobj; exact absurd hobj (by intro h; cases h)
    · exact hx.trans hy.symm
  exact NatTrans.mono_of_mono_app _

/-- Every simplex in `∂Δ[1]` is constant, equal to its value at `0`. -/
private lemma boundary1_const_eq {Δ : SimplexCategoryᵒᵖ}
    (x : (SSet.boundary.{u} 1 : SSet.{u}).obj Δ) (i : Fin (Δ.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv x.1).toOrderHom i =
      (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 := by
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
  have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  have hne_i : (SSet.stdSimplex.objEquiv x.1).toOrderHom i ≠ j := fun h ↦ hj ⟨i, h⟩
  have hne_0 : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 ≠ j := fun h ↦ hj ⟨0, h⟩
  rcases h2 j with rfl | rfl <;>
    rcases h2 ((SSet.stdSimplex.objEquiv x.1).toOrderHom i) with hi | hi <;>
    rcases h2 ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0) with h0 | h0 <;>
    simp_all

/-- Canonical isomorphism `(ihom ∂Δ[1]).obj Q ≅ Q ⊗ Q`. -/
private noncomputable def ihomBoundary1Iso (Q : SSet.{u}) :
    (ihom (SSet.boundary.{u} 1 : SSet.{u})).obj Q ≅ Q ⊗ Q where
  hom :=
    let ev0 : (ihom (SSet.boundary.{u} 1 : SSet.{u})).obj Q ⟶ Q :=
      (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
    let ev1 : (ihom (SSet.boundary.{u} 1 : SSet.{u})).obj Q ⟶ Q :=
      (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
    CartesianMonoidalCategory.lift ev0 ev1
  inv :=
    MonoidalClosed.curry
      { app := fun Δ ↦ TypeCat.ofHom fun p ↦
          if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
        naturality := fun Δ₁ Δ₂ f ↦ by
          apply ConcreteCategory.hom_ext; intro p
          have hconst :
              (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 =
              (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 := by
            change (SSet.stdSimplex.objEquiv p.1.1).toOrderHom (f.unop.toOrderHom 0) =
              (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0
            exact boundary1_const_eq p.1 (f.unop.toOrderHom 0)
          change (if (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 = 0 then
              Q.map f p.2.1 else Q.map f p.2.2) =
            Q.map f (if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2)
          rw [hconst]
          split_ifs <;> rfl }
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rcases p with ⟨x, g⟩
    change (if (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then
        ((MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ g
      else
        ((MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ g) =
      (MonoidalClosed.uncurry (𝟙 ((ihom (SSet.boundary.{u} 1 : SSet.{u})).obj Q))).app Δ (x, g)
    split_ifs with hx0
    · have hx : x = (SSet.boundary.ι (n := 0) (1 : Fin 2)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit) := by
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro i
        change (SSet.stdSimplex.objEquiv x.1).toOrderHom i = _
        rw [boundary1_const_eq x i, hx0]; rfl
      conv_rhs => rw [hx]
      rfl
    · have hx : x = (SSet.boundary.ι (n := 0) (0 : Fin 2)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit) := by
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro i
        change (SSet.stdSimplex.objEquiv x.1).toOrderHom i = _
        rw [boundary1_const_eq x i]
        have hx1 : (SSet.stdSimplex.objEquiv x.1).toOrderHom 0 = 1 := by
          have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
          rcases h2 ((SSet.stdSimplex.objEquiv x.1).toOrderHom 0) with h | h
          · exact absurd h hx0
          · exact h
        rw [hx1]; rfl
      conv_rhs => rw [hx]
      rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      let φ : (SSet.boundary.{u} 1 : SSet.{u}) ⊗ (Q ⊗ Q) ⟶ Q :=
        { app := fun Δ ↦ TypeCat.ofHom fun p ↦
            if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
          naturality := fun Δ₁ Δ₂ f ↦ by
            apply ConcreteCategory.hom_ext; intro p
            have hconst :
                (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 := by
              change (SSet.stdSimplex.objEquiv p.1.1).toOrderHom (f.unop.toOrderHom 0) =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0
              exact boundary1_const_eq p.1 (f.unop.toOrderHom 0)
            change (if (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 = 0 then
                Q.map f p.2.1 else Q.map f p.2.2) =
              Q.map f (if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2)
            rw [hconst]; split_ifs <;> rfl }
      have hpre : MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q =
          MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (1 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ) := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      change (MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) = _
      rw [hpre]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      change (MonoidalClosed.uncurry
          (MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (1 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ))).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, p) = p.1
      rw [MonoidalClosed.uncurry_curry]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      let φ : (SSet.boundary.{u} 1 : SSet.{u}) ⊗ (Q ⊗ Q) ⟶ Q :=
        { app := fun Δ ↦ TypeCat.ofHom fun p ↦
            if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2
          naturality := fun Δ₁ Δ₂ f ↦ by
            apply ConcreteCategory.hom_ext; intro p
            have hconst :
                (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 := by
              change (SSet.stdSimplex.objEquiv p.1.1).toOrderHom (f.unop.toOrderHom 0) =
                (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0
              exact boundary1_const_eq p.1 (f.unop.toOrderHom 0)
            change (if (SSet.stdSimplex.objEquiv ((SSet.boundary.{u} 1 : SSet.{u}).map f p.1).1).toOrderHom 0 = 0 then
                Q.map f p.2.1 else Q.map f p.2.2) =
              Q.map f (if (SSet.stdSimplex.objEquiv p.1.1).toOrderHom 0 = 0 then p.2.1 else p.2.2)
            rw [hconst]; split_ifs <;> rfl }
      have hpre : MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q =
          MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (0 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ) := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      change (MonoidalClosed.curry φ ≫ (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Q (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) = _
      rw [hpre]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro p
      change (MonoidalClosed.uncurry
          (MonoidalClosed.curry ((SSet.boundary.ι (n := 0) (0 : Fin 2) ▷ (Q ⊗ Q)) ≫ φ))).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, p) = p.2
      rw [MonoidalClosed.uncurry_curry]
      rfl

/-- The endpoint evaluation pair `(ev₀, ev₁) : Q^J ⟶ Q × Q` is a `QCatIsofibration` for every
quasicategory `Q`. -/
theorem qcatIsofibration_equivalenceIntervalEvalPair (Q : SSet.QCat.{u}) :
    QCatIsofibration
      (CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ Q.obj)
        (equivalenceIntervalEval₁ Q.obj)) := by
  let j : (SSet.boundary.{u} 1 : SSet.{u}) ⟶ CategoryTheory.nerve EquivalenceInterval.{u} :=
    (SSet.boundary.{u} 1).ι ≫ equivalenceIntervalInclusion.{u}
  have : Mono j := mono_comp _ _
  have hres : QCatIsofibration (functorQCatRestriction j Q).hom :=
    qcatIsofibration_functorQCatRestriction j Q
  have hiso : QCatIsofibration (ihomBoundary1Iso Q.obj).hom :=
    qcatIsofibration_of_iso (ihomBoundary1Iso Q.obj)
  have hcomp : (MonoidalClosed.pre j).app Q.obj ≫ (ihomBoundary1Iso Q.obj).hom =
      CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ Q.obj)
        (equivalenceIntervalEval₁ Q.obj) := by
    apply CartesianMonoidalCategory.hom_ext
    · dsimp only [ihomBoundary1Iso]
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      rw [equivalenceIntervalEval₀_eq_pre_comp]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro g
      change (MonoidalClosed.uncurry
          ((MonoidalClosed.pre j).app Q.obj ≫
            (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (1 : Fin 2))).app Q.obj)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g) =
        (MonoidalClosed.uncurry
          ((MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q.obj)).app Δ
          (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app Δ PUnit.unit, g)
      rw [MonoidalClosed.uncurry_pre_app,
        ← Category.id_comp ((MonoidalClosed.pre j).app Q.obj),
        MonoidalClosed.uncurry_pre_app,
        ← Category.id_comp ((MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q.obj),
        MonoidalClosed.uncurry_pre_app]
      change (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q.obj))).app Δ
          (equivalenceIntervalInclusion.{u}.app Δ
            (((SSet.boundary.ι (n := 0) (1 : Fin 2) ≫ (SSet.boundary.{u} 1).ι).app Δ
              (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
                (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit))), g) =
        (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q.obj))).app Δ
          (equivalenceIntervalInclusion.{u}.app Δ
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex0).app Δ PUnit.unit), g)
      congr 1
    · dsimp only [ihomBoundary1Iso]
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      dsimp only [equivalenceIntervalEval₁]
      apply NatTrans.ext; funext Δ; apply ConcreteCategory.hom_ext; intro g
      change (MonoidalClosed.uncurry
          ((MonoidalClosed.pre j).app Q.obj ≫
            (MonoidalClosed.pre (SSet.boundary.ι (n := 0) (0 : Fin 2))).app Q.obj)).app Δ
          (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
            (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit, g) =
        (MonoidalClosed.uncurry
          ((MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q.obj)).app Δ
          (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app Δ PUnit.unit, g)
      rw [MonoidalClosed.uncurry_pre_app,
        ← Category.id_comp ((MonoidalClosed.pre j).app Q.obj),
        MonoidalClosed.uncurry_pre_app,
        ← Category.id_comp ((MonoidalClosed.pre equivalenceIntervalInclusion.{u}).app Q.obj),
        MonoidalClosed.uncurry_pre_app]
      change (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q.obj))).app Δ
          (equivalenceIntervalInclusion.{u}.app Δ
            (((SSet.boundary.ι (n := 0) (0 : Fin 2) ≫ (SSet.boundary.{u} 1).ι).app Δ
              (((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm
                (SSet.stdSimplex.const 0 0 (op ⦋0⦌))).app Δ PUnit.unit))), g) =
        (MonoidalClosed.uncurry (𝟙 ((ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj Q.obj))).app Δ
          (equivalenceIntervalInclusion.{u}.app Δ
            (((SSet.unitHomEquiv (Δ[1] : SSet.{u})).symm stdSimplex1Vertex1).app Δ PUnit.unit), g)
      congr 1
  rw [← hcomp]
  exact qcatIsofibration_comp hres hiso

/-- The second projection `A ⊗ B ⟶ B` is a `QCatIsofibration` whenever `A` is a quasicategory. -/
theorem qcatIsofibration_snd_prod (A B : SSet.{u}) [SSet.Quasicategory A] :
    QCatIsofibration (CartesianMonoidalCategory.snd A B) := by
  have hA_term : SSet.InnerFibration (SSet.stdSimplex.isTerminalObj₀.from A) :=
    (SSet.quasicategory_iff_of_isTerminal (SSet.stdSimplex.isTerminalObj₀.from A)
      SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  refine ⟨?_, ?_⟩
  · rw [SSet.innerFibration_iff]
    intro X Y i hi
    have hAi : HasLiftingProperty i (SSet.stdSimplex.isTerminalObj₀.from A) :=
      (SSet.innerFibration_iff _).1 hA_term i hi
    constructor
    intro u v sq
    have hsqA : CommSq (u ≫ CartesianMonoidalCategory.fst A B) i
        (SSet.stdSimplex.isTerminalObj₀.from A)
        (SSet.stdSimplex.isTerminalObj₀.from Y) :=
      ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine ⟨⟨{ l := CartesianMonoidalCategory.lift hsqA.lift v, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hsqA.fac_left]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, sq.w]
    · exact CartesianMonoidalCategory.lift_snd _ _
  · constructor
    intro u v sq
    let lA : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ A :=
      SSet.stdSimplex.isTerminalObj₀.from (CategoryTheory.nerve EquivalenceInterval.{u}) ≫
        u ≫ CartesianMonoidalCategory.fst A B
    refine ⟨⟨{ l := CartesianMonoidalCategory.lift lA v, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
        dsimp only [lA]
        rw [← Category.assoc,
          SSet.stdSimplex.isTerminalObj₀.hom_ext
            (equivalenceIntervalZeroInclusion.{u} ≫
              SSet.stdSimplex.isTerminalObj₀.from (CategoryTheory.nerve EquivalenceInterval.{u}))
            (𝟙 (Δ[0] : SSet.{u})),
          Category.id_comp]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, sq.w]
    · exact CartesianMonoidalCategory.lift_snd _ _

/-! ### Equivalence-Path-Space Factorization `A ⟶ E_f ⟶ B` -/

/-- The equivalence-path-space `E_f := A ×_B B^J` of a morphism `f : A ⟶ B` of simplicial sets,
where `J = CategoryTheory.nerve EquivalenceInterval.{u}`. -/
noncomputable abbrev qcatEquivPathSpace {A B : SSet.{u}} (f : A ⟶ B) : SSet.{u} :=
  pullback f (equivalenceIntervalEval₀ B)

/-- First projection `E_f ⟶ A`. -/
noncomputable abbrev qcatEquivPathSpaceFst {A B : SSet.{u}} (f : A ⟶ B) :
    qcatEquivPathSpace f ⟶ A :=
  pullback.fst f (equivalenceIntervalEval₀ B)

/-- Path projection `E_f ⟶ B^J`. -/
noncomputable abbrev qcatEquivPathSpacePath {A B : SSet.{u}} (f : A ⟶ B) :
    qcatEquivPathSpace f ⟶ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj B :=
  pullback.snd f (equivalenceIntervalEval₀ B)

/-- Target projection `E_f ⟶ B` obtained by evaluating the equivalence path at `1`. -/
noncomputable def qcatEquivPathSpaceProj {A B : SSet.{u}} (f : A ⟶ B) :
    qcatEquivPathSpace f ⟶ B :=
  qcatEquivPathSpacePath f ≫ equivalenceIntervalEval₁ B

/-- Canonical constant-path section `A ⟶ E_f`. -/
noncomputable def qcatEquivPathSpaceSec {A B : SSet.{u}} (f : A ⟶ B) :
    A ⟶ qcatEquivPathSpace f :=
  pullback.lift (𝟙 A) (f ≫ equivalenceIntervalConst B) (by
    rw [Category.id_comp, Category.assoc, equivalenceIntervalConst_comp_eval₀, Category.comp_id])

@[simp]
lemma qcatEquivPathSpaceSec_comp_fst {A B : SSet.{u}} (f : A ⟶ B) :
    qcatEquivPathSpaceSec f ≫ qcatEquivPathSpaceFst f = 𝟙 A :=
  pullback.lift_fst _ _ _

@[simp]
lemma qcatEquivPathSpaceSec_comp_path {A B : SSet.{u}} (f : A ⟶ B) :
    qcatEquivPathSpaceSec f ≫ qcatEquivPathSpacePath f = f ≫ equivalenceIntervalConst B :=
  pullback.lift_snd _ _ _

@[simp]
lemma qcatEquivPathSpaceSec_comp_proj {A B : SSet.{u}} (f : A ⟶ B) :
    qcatEquivPathSpaceSec f ≫ qcatEquivPathSpaceProj f = f := by
  dsimp only [qcatEquivPathSpaceProj]
  rw [← Category.assoc, qcatEquivPathSpaceSec_comp_path, Category.assoc,
    equivalenceIntervalConst_comp_eval₁, Category.comp_id]

/-- `qcatEquivPathSpaceFst f : E_f ⟶ A` has the right lifting property against all monomorphisms
whenever `B` is a quasicategory. -/
theorem qcatEquivPathSpaceFst_mem_monomorphisms_rlp
    {A B : SSet.{u}} [SSet.Quasicategory B] (f : A ⟶ B) :
    (monomorphisms SSet.{u}).rlp (qcatEquivPathSpaceFst f) := by
  have h0 : (monomorphisms SSet.{u}).rlp (equivalenceIntervalEval₀ B) :=
    equivalenceIntervalEval₀_mem_monomorphisms_rlp B
  exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback f (equivalenceIntervalEval₀ B)).flip h0

/-- `qcatEquivPathSpaceFst f : E_f ⟶ A` is a `QCatIsofibration` whenever `B` is a quasicategory. -/
theorem qcatEquivPathSpaceFst_isofibration
    {A B : SSet.{u}} [SSet.Quasicategory B] (f : A ⟶ B) :
    QCatIsofibration (qcatEquivPathSpaceFst f) := by
  have hrlp := qcatEquivPathSpaceFst_mem_monomorphisms_rlp f
  refine ⟨?_, hrlp equivalenceIntervalZeroInclusion.{u}
    (monomorphisms.infer_property equivalenceIntervalZeroInclusion.{u})⟩
  rw [SSet.innerFibration_iff]
  intro X Y i hi
  have : Mono i := by
    cases hi
    infer_instance
  exact hrlp i (monomorphisms.infer_property i)

/-- `qcatEquivPathSpace f` is a quasicategory whenever `A` and `B` are quasicategories. -/
instance qcatEquivPathSpace_quasicategory
    {A B : SSet.{u}} [SSet.Quasicategory A] [SSet.Quasicategory B] (f : A ⟶ B) :
    SSet.Quasicategory (qcatEquivPathSpace f) := by
  have : SSet.InnerFibration (qcatEquivPathSpaceFst f) :=
    (qcatEquivPathSpaceFst_isofibration f).innerFibration
  have : SSet.InnerFibration (SSet.stdSimplex.isTerminalObj₀.from A) :=
    (SSet.quasicategory_iff_of_isTerminal (SSet.stdSimplex.isTerminalObj₀.from A)
      SSet.stdSimplex.isTerminalObj₀).1 inferInstance
  have hterm_iso : QCatIsofibration (SSet.stdSimplex.isTerminalObj₀.from A) :=
    ⟨inferInstance, ⟨by
      intro u v _
      exact ⟨⟨{
        l := SSet.stdSimplex.isTerminalObj₀.from (CategoryTheory.nerve EquivalenceInterval.{u}) ≫ u,
        fac_left := by
          rw [← Category.assoc,
            SSet.stdSimplex.isTerminalObj₀.hom_ext
              (equivalenceIntervalZeroInclusion.{u} ≫
                SSet.stdSimplex.isTerminalObj₀.from (CategoryTheory.nerve EquivalenceInterval.{u}))
              (𝟙 (Δ[0] : SSet.{u})),
            Category.id_comp],
        fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩⟩⟩
  have hcomp : SSet.InnerFibration
      (qcatEquivPathSpaceFst f ≫ SSet.stdSimplex.isTerminalObj₀.from A) :=
    (qcatIsofibration_comp (qcatEquivPathSpaceFst_isofibration f) hterm_iso).innerFibration
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
    (qcatEquivPathSpaceFst f ≫ SSet.stdSimplex.isTerminalObj₀.from A)
    (SSet.stdSimplex.isTerminalObj₀.from (qcatEquivPathSpace f))] at hcomp
  exact (SSet.quasicategory_iff_of_isTerminal
    (SSet.stdSimplex.isTerminalObj₀.from (qcatEquivPathSpace f))
    SSet.stdSimplex.isTerminalObj₀).2 hcomp

/-- `qcatEquivPathSpace f` as an object of `SSet.QCat.{u}`. -/
noncomputable def qcatEquivPathSpaceQCat {A B : SSet.QCat.{u}} (f : A ⟶ B) : SSet.QCat.{u} :=
  haveI : SSet.Quasicategory A.obj := A.property
  haveI : SSet.Quasicategory B.obj := B.property
  ⟨qcatEquivPathSpace f.hom, qcatEquivPathSpace_quasicategory f.hom⟩

/-- The target projection `qcatEquivPathSpaceProj f : E_f ⟶ B` is a `QCatIsofibration` whenever
`A` and `B` are quasicategories. -/
theorem qcatEquivPathSpaceProj_isofibration
    {A B : SSet.{u}} [SSet.Quasicategory A] [SSet.Quasicategory B] (f : A ⟶ B) :
    QCatIsofibration (qcatEquivPathSpaceProj f) := by
  let evPair : (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).obj B ⟶ B ⊗ B :=
    CartesianMonoidalCategory.lift (equivalenceIntervalEval₀ B) (equivalenceIntervalEval₁ B)
  let pairMap : qcatEquivPathSpace f ⟶ A ⊗ B :=
    CartesianMonoidalCategory.lift (qcatEquivPathSpaceFst f) (qcatEquivPathSpaceProj f)
  let baseMap : A ⊗ B ⟶ B ⊗ B :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst A B ≫ f)
      (CartesianMonoidalCategory.snd A B)
  have hpb : IsPullback pairMap (qcatEquivPathSpacePath f) baseMap evPair := by
    refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift
      (s.fst ≫ CartesianMonoidalCategory.fst A B) s.snd ?_) ?_ ?_ ?_⟩⟩
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [pairMap, baseMap, evPair, Category.assoc, CartesianMonoidalCategory.lift_fst]
        rw [← Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact pullback.condition
      · simp only [pairMap, baseMap, evPair, Category.assoc, CartesianMonoidalCategory.lift_snd]
        rfl
    · have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst B B) s.condition
      simpa only [baseMap, evPair, Category.assoc, CartesianMonoidalCategory.lift_fst] using h1
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc]
        simp only [pairMap, CartesianMonoidalCategory.lift_fst]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc]
        simp only [pairMap, qcatEquivPathSpaceProj, CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc, pullback.lift_snd]
        have h2 := congrArg (· ≫ CartesianMonoidalCategory.snd B B) s.condition
        simpa only [baseMap, evPair, Category.assoc, CartesianMonoidalCategory.lift_snd] using h2.symm
    · intro s
      exact pullback.lift_snd _ _ _
    · intro s m hm1 hm2
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        have h1 := congrArg (· ≫ CartesianMonoidalCategory.fst A B) hm1
        simpa only [pairMap, Category.assoc, CartesianMonoidalCategory.lift_fst] using h1
      · rw [pullback.lift_snd]
        exact hm2
  have hpair_iso : QCatIsofibration pairMap :=
    qcatIsofibration_of_isPullback hpb
      (qcatIsofibration_equivalenceIntervalEvalPair ⟨B, inferInstance⟩)
  have hsnd_iso : QCatIsofibration (CartesianMonoidalCategory.snd A B) :=
    qcatIsofibration_snd_prod A B
  have hfac : pairMap ≫ CartesianMonoidalCategory.snd A B = qcatEquivPathSpaceProj f :=
    CartesianMonoidalCategory.lift_snd _ _
  rw [← hfac]
  exact qcatIsofibration_comp hpair_iso hsnd_iso

/-- `qcatEquivPathSpaceFst f.hom : E_f ⟶ A` is a bicategorical equivalence. -/
theorem qcatEquivPathSpaceFst_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (qcatEquivPathSpaceFst f.hom) :
        qcatEquivPathSpaceQCat f ⟶ A) := by
  have : SSet.Quasicategory B.obj := B.property
  exact monoRLP_isBicategoricalEquivalence _ (qcatEquivPathSpaceFst_mem_monomorphisms_rlp f.hom)

/-- `qcatEquivPathSpaceSec f.hom : A ⟶ E_f` is a bicategorical equivalence. -/
theorem qcatEquivPathSpaceSec_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (f : A ⟶ B) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (qcatEquivPathSpaceSec f.hom) :
        A ⟶ qcatEquivPathSpaceQCat f) := by
  have hcomp :
      (ObjectProperty.homMk (qcatEquivPathSpaceSec f.hom) : A ⟶ qcatEquivPathSpaceQCat f) ≫
      (ObjectProperty.homMk (qcatEquivPathSpaceFst f.hom) : qcatEquivPathSpaceQCat f ⟶ A) = 𝟙 A := by
    apply ObjectProperty.hom_ext
    exact qcatEquivPathSpaceSec_comp_fst f.hom
  exact IsBicategoricalEquivalence.of_comp_right
    (qcatEquivPathSpaceFst_isBicategoricalEquivalence f)
    (by rw [hcomp]; exact isBicategoricalEquivalence_id A)

/-- When `f : A ⟶ B` is a bicategorical equivalence, `qcatEquivPathSpaceProj f.hom : E_f ⟶ B`
is a bicategorical equivalence. -/
theorem qcatEquivPathSpaceProj_isBicategoricalEquivalence
    {A B : SSet.QCat.{u}} (f : A ⟶ B) (hf : IsBicategoricalEquivalence f) :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (qcatEquivPathSpaceProj f.hom) :
        qcatEquivPathSpaceQCat f ⟶ B) := by
  have hcomp :
      (ObjectProperty.homMk (qcatEquivPathSpaceSec f.hom) : A ⟶ qcatEquivPathSpaceQCat f) ≫
      (ObjectProperty.homMk (qcatEquivPathSpaceProj f.hom) : qcatEquivPathSpaceQCat f ⟶ B) = f := by
    apply ObjectProperty.hom_ext
    exact qcatEquivPathSpaceSec_comp_proj f.hom
  exact IsBicategoricalEquivalence.of_comp_left
    (qcatEquivPathSpaceSec_isBicategoricalEquivalence f)
    (by rw [hcomp]; exact hf)

/-- When `f : A ⟶ B` is a bicategorical equivalence in `SSet.QCat.{u}`, the target projection
`qcatEquivPathSpaceProj f.hom : E_f ⟶ B` has the right lifting property against all
monomorphisms in `SSet.{u}`. -/
theorem qcatEquivPathSpaceProj_mem_monomorphisms_rlp
    {A B : SSet.QCat.{u}} (f : A ⟶ B) (hf : IsBicategoricalEquivalence f) :
    (monomorphisms SSet.{u}).rlp (qcatEquivPathSpaceProj f.hom) := by
  have : SSet.Quasicategory A.obj := A.property
  have : SSet.Quasicategory B.obj := B.property
  exact monomorphisms_rlp_of_qcatIsofibration_and_isBicategoricalEquivalence
    (ObjectProperty.homMk (qcatEquivPathSpaceProj f.hom) : qcatEquivPathSpaceQCat f ⟶ B)
    (qcatEquivPathSpaceProj_isofibration f.hom)
    (qcatEquivPathSpaceProj_isBicategoricalEquivalence f hf)

/-! ### Strict Functoriality on Morphisms of Arrows & Towers -/

/-- Functorial map `E_{f₁} ⟶ E_{f₂}` induced by a commutative square `f₁ ≫ gB = gA ≫ f₂`. -/
noncomputable def qcatEquivPathSpaceMap
    {A₁ B₁ A₂ B₂ : SSet.{u}} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (gA : A₁ ⟶ A₂) (gB : B₁ ⟶ B₂) (hsq : f₁ ≫ gB = gA ≫ f₂) :
    qcatEquivPathSpace f₁ ⟶ qcatEquivPathSpace f₂ :=
  pullback.lift
    (qcatEquivPathSpaceFst f₁ ≫ gA)
    (qcatEquivPathSpacePath f₁ ≫ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).map gB)
    (by
      rw [Category.assoc, ← hsq, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc]
      congr 1)

@[simp]
lemma qcatEquivPathSpaceMap_comp_fst
    {A₁ B₁ A₂ B₂ : SSet.{u}} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (gA : A₁ ⟶ A₂) (gB : B₁ ⟶ B₂) (hsq : f₁ ≫ gB = gA ≫ f₂) :
    qcatEquivPathSpaceMap gA gB hsq ≫ qcatEquivPathSpaceFst f₂ =
      qcatEquivPathSpaceFst f₁ ≫ gA :=
  pullback.lift_fst _ _ _

@[simp]
lemma qcatEquivPathSpaceMap_comp_path
    {A₁ B₁ A₂ B₂ : SSet.{u}} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (gA : A₁ ⟶ A₂) (gB : B₁ ⟶ B₂) (hsq : f₁ ≫ gB = gA ≫ f₂) :
    qcatEquivPathSpaceMap gA gB hsq ≫ qcatEquivPathSpacePath f₂ =
      qcatEquivPathSpacePath f₁ ≫ (ihom (CategoryTheory.nerve EquivalenceInterval.{u})).map gB :=
  pullback.lift_snd _ _ _

@[simp]
lemma qcatEquivPathSpaceMap_comp_proj
    {A₁ B₁ A₂ B₂ : SSet.{u}} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (gA : A₁ ⟶ A₂) (gB : B₁ ⟶ B₂) (hsq : f₁ ≫ gB = gA ≫ f₂) :
    qcatEquivPathSpaceMap gA gB hsq ≫ qcatEquivPathSpaceProj f₂ =
      qcatEquivPathSpaceProj f₁ ≫ gB := by
  dsimp only [qcatEquivPathSpaceProj]
  rw [← Category.assoc, qcatEquivPathSpaceMap_comp_path, Category.assoc, Category.assoc]
  congr 1

@[simp]
lemma qcatEquivPathSpaceSec_comp_map
    {A₁ B₁ A₂ B₂ : SSet.{u}} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (gA : A₁ ⟶ A₂) (gB : B₁ ⟶ B₂) (hsq : f₁ ≫ gB = gA ≫ f₂) :
    qcatEquivPathSpaceSec f₁ ≫ qcatEquivPathSpaceMap gA gB hsq =
      gA ≫ qcatEquivPathSpaceSec f₂ := by
  apply pullback.hom_ext
  · rw [Category.assoc, qcatEquivPathSpaceMap_comp_fst, ← Category.assoc,
      qcatEquivPathSpaceSec_comp_fst, Category.id_comp, Category.assoc,
      qcatEquivPathSpaceSec_comp_fst, Category.comp_id]
  · rw [Category.assoc, qcatEquivPathSpaceMap_comp_path, ← Category.assoc,
      qcatEquivPathSpaceSec_comp_path, Category.assoc, Category.assoc,
      qcatEquivPathSpaceSec_comp_path, ← Category.assoc gA f₂, ← hsq, Category.assoc]
    congr 1
    apply MonoidalClosed.uncurry_injective
    dsimp only [equivalenceIntervalConst, constantInternalHomFamily]
    rw [MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, Category.comp_id, Category.comp_id]
    rfl

lemma qcatEquivPathSpaceMap_id {A B : SSet.{u}} (f : A ⟶ B) :
    qcatEquivPathSpaceMap (𝟙 A) (𝟙 B) (by simp) = 𝟙 (qcatEquivPathSpace f) := by
  apply pullback.hom_ext
  · rw [qcatEquivPathSpaceMap_comp_fst, Category.comp_id, Category.id_comp]
  · rw [qcatEquivPathSpaceMap_comp_path, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

lemma qcatEquivPathSpaceMap_comp
    {A₁ B₁ A₂ B₂ A₃ B₃ : SSet.{u}} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    (gA : A₁ ⟶ A₂) (gB : B₁ ⟶ B₂) (h₁ : f₁ ≫ gB = gA ≫ f₂)
    (hA : A₂ ⟶ A₃) (hB : B₂ ⟶ B₃) (h₂ : f₂ ≫ hB = hA ≫ f₃) :
    qcatEquivPathSpaceMap gA gB h₁ ≫ qcatEquivPathSpaceMap hA hB h₂ =
      qcatEquivPathSpaceMap (gA ≫ hA) (gB ≫ hB)
        (by rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, qcatEquivPathSpaceMap_comp_fst, ← Category.assoc,
      qcatEquivPathSpaceMap_comp_fst, qcatEquivPathSpaceMap_comp_fst, Category.assoc]
  · rw [Category.assoc, qcatEquivPathSpaceMap_comp_path, ← Category.assoc,
      qcatEquivPathSpaceMap_comp_path, qcatEquivPathSpaceMap_comp_path,
      CategoryTheory.Functor.map_comp, Category.assoc]

/-- Strict diagram-level equivalence-path-space functor `E_α : J ⥤ SSet.{u}` for any natural
transformation `α : F ⟶ G` between diagrams `F, G : J ⥤ SSet.{u}` (in particular, towers
`J = ℕᵒᵖ`). -/
noncomputable def qcatEquivPathSpaceDiagram {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G) : J ⥤ SSet.{u} where
  obj j := qcatEquivPathSpace (α.app j)
  map u := qcatEquivPathSpaceMap (F.map u) (G.map u) (α.naturality u).symm
  map_id j := by
    simp only [CategoryTheory.Functor.map_id]
    exact qcatEquivPathSpaceMap_id (α.app j)
  map_comp u v := by
    simp only [CategoryTheory.Functor.map_comp]
    exact (qcatEquivPathSpaceMap_comp (F.map u) (G.map u) (α.naturality u).symm
      (F.map v) (G.map v) (α.naturality v).symm).symm

/-- Natural section `F ⟶ E_α`. -/
noncomputable def qcatEquivPathSpaceDiagramSec {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G) : F ⟶ qcatEquivPathSpaceDiagram α where
  app j := qcatEquivPathSpaceSec (α.app j)
  naturality _ _ u := (qcatEquivPathSpaceSec_comp_map (F.map u) (G.map u) (α.naturality u).symm).symm

/-- Natural first projection `E_α ⟶ F`. -/
noncomputable def qcatEquivPathSpaceDiagramFst {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G) : qcatEquivPathSpaceDiagram α ⟶ F where
  app j := qcatEquivPathSpaceFst (α.app j)
  naturality _ _ u := qcatEquivPathSpaceMap_comp_fst (F.map u) (G.map u) (α.naturality u).symm

/-- Natural target projection `E_α ⟶ G`. -/
noncomputable def qcatEquivPathSpaceDiagramProj {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G) : qcatEquivPathSpaceDiagram α ⟶ G where
  app j := qcatEquivPathSpaceProj (α.app j)
  naturality _ _ u := qcatEquivPathSpaceMap_comp_proj (F.map u) (G.map u) (α.naturality u).symm

@[simp]
lemma qcatEquivPathSpaceDiagramSec_comp_fst {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G) :
    qcatEquivPathSpaceDiagramSec α ≫ qcatEquivPathSpaceDiagramFst α = 𝟙 F := by
  apply NatTrans.ext; funext j
  exact qcatEquivPathSpaceSec_comp_fst (α.app j)

@[simp]
lemma qcatEquivPathSpaceDiagramSec_comp_proj {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G) :
    qcatEquivPathSpaceDiagramSec α ≫ qcatEquivPathSpaceDiagramProj α = α := by
  apply NatTrans.ext; funext j
  exact qcatEquivPathSpaceSec_comp_proj (α.app j)

/-- Levelwise trivial-fibration property for `E_α ⟶ F` whenever `G` is levelwise a quasicategory. -/
theorem qcatEquivPathSpaceDiagramFst_app_mem_monomorphisms_rlp {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G)
    (hG : ∀ j, SSet.Quasicategory (G.obj j)) (j : J) :
    (monomorphisms SSet.{u}).rlp ((qcatEquivPathSpaceDiagramFst α).app j) := by
  have : SSet.Quasicategory (G.obj j) := hG j
  exact qcatEquivPathSpaceFst_mem_monomorphisms_rlp (α.app j)

/-- Levelwise `QCatIsofibration` property for `E_α ⟶ G` whenever `F` and `G` are levelwise
quasicategories. -/
theorem qcatEquivPathSpaceDiagramProj_app_isofibration {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G)
    (hF : ∀ j, SSet.Quasicategory (F.obj j)) (hG : ∀ j, SSet.Quasicategory (G.obj j)) (j : J) :
    QCatIsofibration ((qcatEquivPathSpaceDiagramProj α).app j) := by
  have : SSet.Quasicategory (F.obj j) := hF j
  have : SSet.Quasicategory (G.obj j) := hG j
  exact qcatEquivPathSpaceProj_isofibration (α.app j)

/-- Levelwise trivial-fibration property for `E_α ⟶ G` whenever `F` and `G` are levelwise
quasicategories and `α` is a levelwise bicategorical equivalence. -/
theorem qcatEquivPathSpaceDiagramProj_app_mem_monomorphisms_rlp {J : Type*} [Category J]
    {F G : J ⥤ SSet.{u}} (α : F ⟶ G)
    (hF : ∀ j, SSet.Quasicategory (F.obj j)) (hG : ∀ j, SSet.Quasicategory (G.obj j))
    (hα : ∀ j, IsBicategoricalEquivalence
      (ObjectProperty.homMk (α.app j) :
        (⟨F.obj j, hF j⟩ : SSet.QCat.{u}) ⟶ ⟨G.obj j, hG j⟩))
    (j : J) :
    (monomorphisms SSet.{u}).rlp ((qcatEquivPathSpaceDiagramProj α).app j) :=
  qcatEquivPathSpaceProj_mem_monomorphisms_rlp
    (ObjectProperty.homMk (α.app j) : (⟨F.obj j, hF j⟩ : SSet.QCat.{u}) ⟶ ⟨G.obj j, hG j⟩)
    (hα j)

end QCatEquivPathSpaceFactorization

end LeanLCAExactChallenge.Infinity
