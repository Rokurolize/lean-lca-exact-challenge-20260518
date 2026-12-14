import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofFiberEquiv
import LeanLCAExactChallenge.Infinity.QCatRoofCoCartesianLifts
import LeanLCAExactChallenge.Infinity.MetrizableDGDirectRoofDescent

/-!
# Concrete `hfib` Descent Equivalence Closure for `underSliceLeftRoof` and `overSliceRightRoof`

This module closes the over-`L` fibrant-replacement identification for both roof families
(`underSliceLeftRoof` and `overSliceRightRoof`) and eliminates the `ψ`, `hψ`, and `hcomm`
obligations from `DirectRoofFiberEquiv.underSliceLeftRoof_hfib_of_smooth_pullback_and_descent`
and `DirectRoofFiberEquiv.overSliceRightRoof_hfib_of_proper_pullback_and_descent`:

1. **Section 1 (`VerticalHomotopyAndLeftAnodyneUniqueness`)**:
   - `leftAnodyneExtensions_whiskerLeft`, `leftFibration_ihom_map`
   - `leftFibration_verticalHomotopy_extend_of_leftAnodyne`,
     `leftFibration_verticalHomotopy_of_agree_on_leftAnodyne`
   - `twoIso_of_verticalHomotopy_leftFibration`,
     `isBicategoricalEquivalence_iff_of_leftFibration_agree_on_leftAnodyne`
   - `isBicategoricalEquivalence_of_left_quasiInverse_and_comp`
   - `isBicategoricalEquivalence_pullback_of_leftFibrations_over_base` and
     `isBicategoricalEquivalence_pullback_of_rightFibrations_over_base`

2. **Section 2 (`UnconditionalOverLReplacementEquivalence`)**:
   - **Group 1**: For EVERY `ell : A ⟶ L` and `x : A.obj _⦋0⦌`, proves unconditionally that
     `underSliceLeftRoofOverLReplacement ell x` (`E_L`) is canonically bicategorically equivalent
     over `L.obj` to BOTH `edgeSourceFiber L.obj (ell x)` (`L_{ell x /}`) and
     `underSliceLeftRoof L (equivEdgeMarking L.obj) (ell x)` (`U_L`).
   - **Group 2**: Exact dual for `overSliceRightRoofOverLReplacement ell x` (`E_L^op ≃ L_{/ ell x} ≃ U_L^op`).

3. **Section 3 (`OverADescentReductionForHFib`)**:
   - `underSliceLeftRoof_hfib_of_overA_groupoidification_and_overADescent`,
     `underSliceLeftRoof_hfib_of_smooth_and_overADescent`,
     `overSliceRightRoof_hfib_of_overA_groupoidification_and_overADescent`, and
     `overSliceRightRoof_hfib_of_proper_and_overADescent`, discharging `hPull`, `ψ`, `hψ`,
     and `hcomm` unconditionally and reducing `hfib` purely to `hSmooth`/`hProper` and
     over-`A` descent `d_A` (`IsBicategoricalEquivalence (underSliceLeftRoofOverAToOverLPullback ell x)`
     and dual), plus Level 0 (under/over) and Level 1 (under) direct-DG specializations.
-/

universe u

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory Simplicial

namespace LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure

open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.MetrizableBoundedComplexes
open LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization
open LeanLCAExactChallenge.Infinity.UnderSliceLeftRoofFibration
open LeanLCAExactChallenge.Infinity.UnderSliceFibrantReplacement
open LeanLCAExactChallenge.Infinity.EquivalenceForcingSystem
open LeanLCAExactChallenge.Infinity.LeftRoofRightPullbackEquiv
open LeanLCAExactChallenge.Infinity.MarkedCartesianLifts
open LeanLCAExactChallenge.Infinity.LeftRoofFiberLocalization
open LeanLCAExactChallenge.Infinity.RoofFiberGroupoidification
open LeanLCAExactChallenge.Infinity.DirectRoofFiberEquiv

local instance (Q : SSet.QCat.{u}) : SSet.Quasicategory Q.obj := Q.property

private lemma edgeIsEquivalence_of_edge_eq_fc {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x₁ y₁ x₂ y₂ : Q _⦋0⦌} (e₁ : SSet.Edge x₁ y₁) (e₂ : SSet.Edge x₂ y₂)
    (h : e₁.edge = e₂.edge)
    (he₂ : EdgeIsEquivalence e₂) : EdgeIsEquivalence e₁ := by
  have hx : x₁ = x₂ := by rw [← e₁.src_eq, ← e₂.src_eq, h]
  have hy : y₁ = y₂ := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, h]
  subst hx; subst hy
  exact (SSet.Edge.ext h).symm ▸ he₂

/-! ## Section 1: Vertical Homotopy Extension, Left-Anodyne Uniqueness & Left-Quasi-Inverse 2-of-3 -/

section VerticalHomotopyAndLeftAnodyneUniqueness

/-- Whiskering a left-anodyne map `j : X ⟶ Y` on the left by any simplicial set `K` is
left-anodyne. -/
lemma leftAnodyneExtensions_whiskerLeft (K : SSet.{u}) {X Y : SSet.{u}}
    {j : X ⟶ Y} (hj : leftAnodyneExtensions j) :
    leftAnodyneExtensions (K ◁ j) := by
  let E₀ : SSet.{u} := SSet.Subcomplex.toSSet (⊥ : SSet.Subcomplex K)
  let i₀ : E₀ ⟶ K := (⊥ : SSet.Subcomplex K).ι
  have : Mono i₀ := by
    infer_instance
  have hE₀Empty : ∀ U (z : E₀.obj U), False := fun _ z ↦ z.2
  let sq := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) i₀ j
  have hsq : leftAnodyneExtensions sq.ι := leftAnodyneExtensions_pushoutObjObjι sq hj
  let zeroMap : (E₀ ⊗ Y) ⟶ (K ⊗ X) :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ False.elim (hE₀Empty U p.1)
      naturality := fun U V _ ↦ by
        apply ConcreteCategory.hom_ext; intro p; exact False.elim (hE₀Empty U p.1) }
  let invInl : sq.pt ⟶ (K ⊗ X) :=
    sq.isPushout.desc (𝟙 (K ⊗ X)) zeroMap (by
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
      exact False.elim (hE₀Empty U p.1))
  let eDom : (K ⊗ X) ≅ sq.pt :=
    { hom := sq.inl
      inv := invInl
      hom_inv_id := sq.isPushout.inl_desc _ _ _
      inv_hom_id := by
        apply sq.isPushout.hom_ext
        · simp [invInl]
        · rw [← Category.assoc, sq.isPushout.inr_desc, Category.comp_id]
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro p
          exact False.elim (hE₀Empty U p.1) }
  have hArrIso : Arrow.mk (K ◁ j) ≅ Arrow.mk sq.ι :=
    Arrow.isoMk eDom (Iso.refl _) (by
      change sq.inl ≫ sq.ι = (K ◁ j) ≫ 𝟙 (K ⊗ Y)
      rw [Category.comp_id, sq.inl_ι]; rfl)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff hArrIso).2 hsq

/-- For any simplicial set `K` and any `LeftFibration p : E ⟶ B`, the induced map
`(ihom K).map p : (ihom K).obj E ⟶ (ihom K).obj B` is a `LeftFibration`. -/
instance leftFibration_ihom_map (K : SSet.{u}) {E B : SSet.{u}}
    (p : E ⟶ B) [LeftFibration p] :
    LeftFibration ((ihom K).map p) := by
  refine ⟨fun A C g hg ↦ ?_⟩
  rw [← (ihom.adjunction K).hasLiftingProperty_iff]
  have hiLA : leftAnodyneExtensions g := leftHornInclusions_le_leftAnodyneExtensions _ hg
  exact leftAnodyneExtensions_hasLiftingProperty (leftAnodyneExtensions_whiskerLeft K hiLA)

/-- Helper: any simplex of `∂Δ[1]` has constant order-hom value at `0`. -/
private lemma boundaryOne_const_asOrderHom_fc {U : SimplexCategoryᵒᵖ}
    (s : (SSet.boundary.{u} 1).obj U) (k : Fin (U.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom s.1 k = SSet.stdSimplex.asOrderHom s.1 0 := by
  by_contra hne
  apply s.2
  intro j
  fin_cases j
  · by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
    · exact ⟨0, h0⟩
    · have h01 : SSet.stdSimplex.asOrderHom s.1 0 = 1 := Fin.eq_one_of_ne_zero _ h0
      have hk1 : SSet.stdSimplex.asOrderHom s.1 k = 1 := by
        have hle := (SSet.stdSimplex.asOrderHom s.1).monotone (Fin.zero_le k)
        rw [h01] at hle; exact le_antisymm (Fin.le_last _) hle
      exact False.elim (hne (hk1.trans h01.symm))
  · by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 1
    · exact ⟨0, h0⟩
    · have h00 : SSet.stdSimplex.asOrderHom s.1 0 = 0 := by
        have hv := (SSet.stdSimplex.asOrderHom s.1 0).isLt
        apply Fin.ext; change (SSet.stdSimplex.asOrderHom s.1 0).val = 0
        have hne1 : (SSet.stdSimplex.asOrderHom s.1 0).val ≠ 1 := fun hc ↦ h0 (Fin.ext hc)
        omega
      have hk1 : SSet.stdSimplex.asOrderHom s.1 k = 1 := by
        have : SSet.stdSimplex.asOrderHom s.1 k ≠ 0 := fun hk0 ↦ hne (hk0.trans h00.symm)
        exact Fin.eq_one_of_ne_zero _ this
      exact ⟨k, hk1⟩

/-- **Vertical Homotopy Extension along a Left-Anodyne Inclusion**:
given a `LeftFibration p : E ⟶ B`, a left-anodyne map `j : K ⟶ X`, two maps `f g : X ⟶ E`
lying over the same map to `B` (`f ≫ p = g ≫ p`), and a vertical homotopy `H_K : Δ[1] ⊗ K ⟶ E`
from `j ≫ f` to `j ≫ g` over `snd ≫ j ≫ f ≫ p`, there exists a vertical homotopy
`H : Δ[1] ⊗ X ⟶ E` from `f` to `g` over `snd ≫ f ≫ p` extending `H_K`. -/
theorem leftFibration_verticalHomotopy_extend_of_leftAnodyne
    {K X E B : SSet.{u}} {p : E ⟶ B} [LeftFibration p]
    {j : K ⟶ X} (hj : leftAnodyneExtensions j)
    {f g : X ⟶ E} (hproj : f ≫ p = g ≫ p)
    (H_K : (Δ[1] : SSet.{u}) ⊗ K ⟶ E)
    (hH_K0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K) ≫ H_K = j ≫ f)
    (hH_K1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K) ≫ H_K = j ≫ g)
    (hH_Kproj : H_K ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) K ≫ j ≫ f ≫ p) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ X ⟶ E,
      ((Δ[1] : SSet.{u}) ◁ j) ≫ H = H_K ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ H = f ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = g ∧
      H ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p := by
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.boundary.{u} 1).ι j
  have hsq : leftAnodyneExtensions sq.ι := leftAnodyneExtensions_pushoutObjObjι sq hj
  have : HasLiftingProperty sq.ι p := leftAnodyneExtensions_hasLiftingProperty hsq
  let topRight : ((SSet.boundary.{u} 1 : SSet.{u}) ⊗ X) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun ⟨s, x⟩ ↦
        if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U x else g.app U x
      naturality := fun U V φ ↦ by
        ext ⟨s, x⟩
        dsimp only [types_comp_apply]
        have hconst : SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map φ s).1) 0 =
            SSet.stdSimplex.asOrderHom s.1 0 := by
          change SSet.stdSimplex.asOrderHom s.1 (φ.unop.toOrderHom 0) =
            SSet.stdSimplex.asOrderHom s.1 0
          exact boundaryOne_const_asOrderHom_fc s (φ.unop.toOrderHom 0)
        change (if SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map φ s).1) 0 = 0
            then f.app V (X.map φ x) else g.app V (X.map φ x)) =
          E.map φ (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U x else g.app U x)
        rw [hconst]
        by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
        · simp only [h0, ↓reduceIte]
          exact ConcreteCategory.congr_hom (f.naturality φ) x
        · simp only [h0, ↓reduceIte]
          exact ConcreteCategory.congr_hom (g.naturality φ) x }
  have hcompat :
      (((MonoidalCategory.curriedTensor SSet.{u}).map (SSet.boundary.{u} 1).ι).app K) ≫ H_K =
        (((MonoidalCategory.curriedTensor SSet.{u}).obj (SSet.boundary.{u} 1 : SSet.{u})).map j) ≫
          topRight := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, k⟩
    change H_K.app U (s.1, k) =
      if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U (j.app U k) else g.app U (j.app U k)
    by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
    · simp only [h0, ↓reduceIte]
      have hs0 : s.1 = (SSet.const stdSimplex1Vertex0).app U k := by
        apply SSet.stdSimplex.ext; intro i
        exact (boundaryOne_const_asOrderHom_fc s i).trans h0
      rw [hs0]
      exact ConcreteCategory.congr_hom
        (congrArg (fun φ : K ⟶ E ↦ φ.app U) hH_K0) k
    · simp only [h0, ↓reduceIte]
      have h1 : SSet.stdSimplex.asOrderHom s.1 0 = 1 := Fin.eq_one_of_ne_zero _ h0
      have hs1 : s.1 = (SSet.const stdSimplex1Vertex1).app U k := by
        apply SSet.stdSimplex.ext; intro i
        exact (boundaryOne_const_asOrderHom_fc s i).trans h1
      rw [hs1]
      exact ConcreteCategory.congr_hom
        (congrArg (fun φ : K ⟶ E ↦ φ.app U) hH_K1) k
  let topMap : sq.pt ⟶ E := sq.isPushout.desc H_K topRight hcompat
  have hsqComm :
      CommSq topMap sq.ι p (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p) :=
    ⟨by
      apply sq.isPushout.hom_ext
      · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc]
        change H_K ≫ p =
          ((Δ[1] : SSet.{u}) ◁ j) ≫ CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p
        rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        exact hH_Kproj
      · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, x⟩
        change p.app U (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U x else g.app U x) =
          p.app U (f.app U x)
        by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
        · simp only [h0, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
          exact (ConcreteCategory.congr_hom
            (congrArg (fun φ : X ⟶ B ↦ φ.app U) hproj) x).symm⟩
  refine ⟨hsqComm.lift, ?_, ?_, ?_, hsqComm.fac_right⟩
  · change ((MonoidalCategory.curriedTensor SSet.{u}).obj (Δ[1] : SSet.{u})).map j ≫ hsqComm.lift = H_K
    rw [← sq.inl_ι, Category.assoc, hsqComm.fac_left, sq.isPushout.inl_desc]
  · let v0 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          ⟨(SSet.stdSimplex.δ (1 : Fin 2)).app U s, by
            intro hsurj; obtain ⟨i, hi⟩ := hsurj 1
            have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
            have : (Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 1 := hi
            rw [hs] at this; exact absurd this (by decide)⟩
        naturality := fun U V φ ↦ by
          ext s; apply Subtype.ext
          exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ (1 : Fin 2)).naturality φ) s }
    have hv0_ι : v0 ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (1 : Fin 2) := rfl
    have hfactor : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v0) (𝟙 X) ≫ sq.inr ≫ sq.ι := by
      rw [sq.inr_ι]
      change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v0) (𝟙 X) ≫ ((SSet.boundary.{u} 1).ι ▷ X)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, hv0_ι]
        ext U x; apply SSet.stdSimplex.ext; intro i; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hfactor, Category.assoc, Category.assoc, hsqComm.fac_left, sq.isPushout.inr_desc]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 0 then f.app U x else g.app U x) = f.app U x
    have hval : SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 0 := rfl
    simp [hval]
  · let v1 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          ⟨(SSet.stdSimplex.δ (0 : Fin 2)).app U s, by
            intro hsurj; obtain ⟨i, hi⟩ := hsurj 0
            have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
            have : (Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 0 := hi
            rw [hs] at this; exact absurd this (by decide)⟩
        naturality := fun U V φ ↦ by
          ext s; apply Subtype.ext
          exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ (0 : Fin 2)).naturality φ) s }
    have hv1_ι : v1 ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (0 : Fin 2) := rfl
    have hfactor : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v1) (𝟙 X) ≫ sq.inr ≫ sq.ι := by
      rw [sq.inr_ι]
      change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v1) (𝟙 X) ≫ ((SSet.boundary.{u} 1).ι ▷ X)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, hv1_ι]
        ext U x; apply SSet.stdSimplex.ext; intro i; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hfactor, Category.assoc, Category.assoc, hsqComm.fac_left, sq.isPushout.inr_desc]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 0 then f.app U x else g.app U x) = g.app U x
    have hval : SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 1 := rfl
    simp [hval]

/-- **Vertical Homotopy Uniqueness on a Left-Anodyne Subcomplex**:
if two maps `f g : X ⟶ E` into a `LeftFibration p : E ⟶ B` lie over the same map to `B`
(`f ≫ p = g ≫ p`) and agree on a left-anodyne map `j : K ⟶ X` (`j ≫ f = j ≫ g`), then there
exists a vertical homotopy `H : Δ[1] ⊗ X ⟶ E` from `f` to `g` over `snd ≫ f ≫ p`. -/
theorem leftFibration_verticalHomotopy_of_agree_on_leftAnodyne
    {K X E B : SSet.{u}} {p : E ⟶ B} [LeftFibration p]
    {j : K ⟶ X} (hj : leftAnodyneExtensions j)
    {f g : X ⟶ E} (hproj : f ≫ p = g ≫ p) (hagree : j ≫ f = j ≫ g) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ X ⟶ E,
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ H = f ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = g ∧
      H ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p := by
  obtain ⟨H, _, h0, h1, hp⟩ :=
    leftFibration_verticalHomotopy_extend_of_leftAnodyne (p := p) hj hproj
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) K ≫ j ≫ f)
      (by rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp])
      (by rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp, hagree])
      (by simp [Category.assoc])
  exact ⟨H, h0, h1, hp⟩

/-- Any vertical homotopy `H : Δ[1] ⊗ X ⟶ E` into a `LeftFibration p : E ⟶ B` over a
quasicategory `B` induces a 2-isomorphism `f ≅ g` in `SSet.QCat`. -/
noncomputable def twoIso_of_verticalHomotopy_leftFibration
    {X E B : SSet.QCat.{u}} {p : E.obj ⟶ B.obj} [LeftFibration p]
    {f g : X ⟶ E} (H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ E.obj)
    (hH0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H = f.hom)
    (hH1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H = g.hom)
    (hHproj : H ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj ≫ f.hom ≫ p) :
    letI : Category (X ⟶ E) := SSet.QCat.bicategory.homCategory X E
    f ≅ g :=
  twoIsoOfPointwiseEquivHomotopy H hH0 hH1 fun z ↦ by
    apply LeftFibration.edgeIsEquivalence_of_map p
    let pt : ((Δ[1] : SSet.{u}) ⊗ X.obj) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    have h1 : p.app (op ⦋1⦌) (H.app (op ⦋1⦌) pt) =
        (f.hom ≫ p).app (op ⦋1⦌) (X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) :=
      ConcreteCategory.congr_hom
        (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ B.obj ↦ φ.app (op ⦋1⦌)) hHproj) pt
    have h2 : p.app (op ⦋1⦌) (H.app (op ⦋1⦌) pt) =
        B.obj.map (SimplexCategory.σ (0 : Fin 1)).op ((f.hom ≫ p).app (op ⦋0⦌) z) := by
      have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
        Subsingleton.elim _ _
      rw [h1, ← hconst]
      exact ConcreteCategory.congr_hom ((f.hom ≫ p).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) z
    exact edgeIsEquivalence_of_edge_eq_fc _ (SSet.Edge.id ((f.hom ≫ p).app (op ⦋0⦌) z)) h2
      (edgeIsEquivalence_id ((f.hom ≫ p).app (op ⦋0⦌) z))

/-- If two maps `f g : X ⟶ E` into a `LeftFibration p : E ⟶ B` over a quasicategory `B`
agree over `B` and on a left-anodyne map `j : K ⟶ X`, then `IsBicategoricalEquivalence f ↔
IsBicategoricalEquivalence g`. -/
theorem isBicategoricalEquivalence_iff_of_leftFibration_agree_on_leftAnodyne
    {K : SSet.{u}} {X E B : SSet.QCat.{u}} {p : E.obj ⟶ B.obj} [LeftFibration p]
    {j : K ⟶ X.obj} (hj : leftAnodyneExtensions j)
    {f g : X ⟶ E} (hproj : f.hom ≫ p = g.hom ≫ p) (hagree : j ≫ f.hom = j ≫ g.hom) :
    IsBicategoricalEquivalence f ↔ IsBicategoricalEquivalence g := by
  obtain ⟨H, hH0, hH1, hHproj⟩ :=
    leftFibration_verticalHomotopy_of_agree_on_leftAnodyne (p := p) hj hproj hagree
  let _ : Category (X ⟶ E) := SSet.QCat.bicategory.homCategory X E
  let α : f ≅ g := twoIso_of_verticalHomotopy_leftFibration (p := p) H hH0 hH1 hHproj
  exact ⟨fun hf ↦ isBicategoricalEquivalence_of_twoIso α hf,
    fun hg ↦ isBicategoricalEquivalence_of_twoIso α.symm hg⟩

/-- **Left-Quasi-Inverse + Composite 2-of-3 Lemma in `SSet.QCat`**:
if `Φ : X ⟶ Y`, `Ψ : Y ⟶ Z`, and `τ : Y ⟶ X` satisfy `τ ≫ Φ ≅ 𝟙 Y` and
`IsBicategoricalEquivalence (Φ ≫ Ψ)`, then `Φ`, `Ψ`, and `τ` are all bicategorical equivalences. -/
theorem isBicategoricalEquivalence_of_left_quasiInverse_and_comp
    {X Y Z : SSet.QCat.{u}} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) (τ : Y ⟶ X)
    (hτΦ : letI : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory Y Y
      τ ≫ Φ ≅ 𝟙 Y)
    (hComp : IsBicategoricalEquivalence (Φ ≫ Ψ)) :
    IsBicategoricalEquivalence Φ ∧ IsBicategoricalEquivalence Ψ ∧ IsBicategoricalEquivalence τ := by
  obtain ⟨e, he⟩ := hComp
  let Ω : Z ⟶ X := e.inv
  let _ : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory X X
  let _ : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory Y Y
  let _ : Category (Y ⟶ X) := SSet.QCat.bicategory.homCategory Y X
  let _ : Category (Y ⟶ Z) := SSet.QCat.bicategory.homCategory Y Z
  let hUnit : 𝟙 X ≅ (Φ ≫ Ψ) ≫ Ω :=
    e.unit ≪≫ Bicategory.whiskerRightIso (eqToIso he) Ω
  -- `τ ≅ τ ≫ 𝟙 X ≅ τ ≫ ((Φ ≫ Ψ) ≫ Ω) ≅ (τ ≫ Φ) ≫ (Ψ ≫ Ω) ≅ 𝟙 Y ≫ (Ψ ≫ Ω) ≅ Ψ ≫ Ω`.
  let hτEq : τ ≅ Ψ ≫ Ω :=
    (Bicategory.rightUnitor τ).symm ≪≫
      Bicategory.whiskerLeftIso τ hUnit ≪≫
      (Bicategory.associator τ (Φ ≫ Ψ) Ω).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.associator τ Φ Ψ).symm Ω ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerRightIso hτΦ Ψ) Ω ≪≫
      Bicategory.whiskerRightIso (Bicategory.leftUnitor Ψ) Ω
  let hΦτ : 𝟙 X ≅ Φ ≫ τ :=
    hUnit ≪≫
      Bicategory.associator Φ Ψ Ω ≪≫
      Bicategory.whiskerLeftIso Φ hτEq.symm
  have hΦ : IsBicategoricalEquivalence Φ :=
    isBicategoricalEquivalence_of_twoIsos Φ τ hΦτ hτΦ
  have hτ : IsBicategoricalEquivalence τ :=
    isBicategoricalEquivalence_of_twoIsos τ Φ hτΦ.symm hΦτ.symm
  -- `Ψ ≅ 𝟙 Y ≫ Ψ ≅ (τ ≫ Φ) ≫ Ψ ≅ τ ≫ (Φ ≫ Ψ)`
  let hΨEq : τ ≫ (Φ ≫ Ψ) ≅ Ψ :=
    (Bicategory.associator τ Φ Ψ).symm ≪≫
      Bicategory.whiskerRightIso hτΦ Ψ ≪≫
      Bicategory.leftUnitor Ψ
  have hΨ : IsBicategoricalEquivalence Ψ :=
    isBicategoricalEquivalence_of_twoIso hΨEq (IsBicategoricalEquivalence.comp hτ ⟨e, he⟩)
  exact ⟨hΦ, hΨ, hτ⟩

/-- Pulling back a bicategorical equivalence between left fibrations over `B` along any
morphism `f : A ⟶ B` yields a bicategorical equivalence between the pullbacks. -/
theorem isBicategoricalEquivalence_pullback_of_leftFibrations_over_base
    {A B : SSet.QCat.{u}} {E₁ E₂ : SSet.{u}}
    (f : A.obj ⟶ B.obj)
    (p₁ : E₁ ⟶ B.obj) [LeftFibration p₁]
    (p₂ : E₂ ⟶ B.obj) [LeftFibration p₂]
    (u : E₁ ⟶ E₂) (hu_proj : u ≫ p₂ = p₁)
    (hu_eq :
      have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
      have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
      IsBicategoricalEquivalence
        (ObjectProperty.homMk u : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    have : LeftFibration (pullback.fst f p₁) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback f p₁)
    have : LeftFibration (pullback.fst f p₂) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback f p₂)
    have : SSet.Quasicategory (pullback f p₁) := quasicategory_of_leftFibration (pullback.fst f p₁)
    have : SSet.Quasicategory (pullback f p₂) := quasicategory_of_leftFibration (pullback.fst f p₂)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst f p₁) (pullback.snd f p₁ ≫ u)
          (by rw [Category.assoc, hu_proj, pullback.condition])) :
        (⟨pullback f p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback f p₂, inferInstance⟩) := by
  have : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
  have : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
  have : LeftFibration (pullback.fst f p₁) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback f p₁)
  have : LeftFibration (pullback.fst f p₂) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback f p₂)
  have : SSet.Quasicategory (pullback f p₁) := quasicategory_of_leftFibration (pullback.fst f p₁)
  have : SSet.Quasicategory (pullback f p₂) := quasicategory_of_leftFibration (pullback.fst f p₂)
  have hres := isBicategoricalEquivalence_pullback_of_isofibrations
    (IsPullback.of_hasPullback f p₁) (IsPullback.of_hasPullback f p₂)
    (qcatIsofibration_of_leftFibration p₁) (qcatIsofibration_of_leftFibration p₂)
    (𝟙 A.obj) u (𝟙 B.obj) (by simp) (by simpa using hu_proj)
    (isBicategoricalEquivalence_of_strictIso (Iso.refl A))
    hu_eq
    (isBicategoricalEquivalence_of_strictIso (Iso.refl B))
  let P₁ : SSet.QCat.{u} := ⟨pullback f p₁, inferInstance⟩
  let P₂ : SSet.QCat.{u} := ⟨pullback f p₂, inferInstance⟩
  have hEq :
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst f p₁) (pullback.snd f p₁ ≫ u)
          (by rw [Category.assoc, hu_proj, pullback.condition])) : P₁ ⟶ P₂) =
      ObjectProperty.homMk
        ((IsPullback.of_hasPullback f p₂).lift (pullback.fst f p₁ ≫ 𝟙 A.obj)
          (pullback.snd f p₁ ≫ u)
          (by rw [Category.comp_id, Category.assoc, hu_proj, pullback.condition])) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext <;> simp
  exact Eq.mp (congrArg IsBicategoricalEquivalence hEq.symm) hres

/-- Every `RightFibration` is a `QCatIsofibration`. -/
lemma qcatIsofibration_of_rightFibration {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] :
    QCatIsofibration p where
  innerFibration := inferInstance
  liftEquivInterval := by
    have hL : LeftFibration (SSet.opFunctor.{u}.map p) :=
      (rightFibration_iff_leftFibration_op p).1 inferInstance
    have hQI : QCatIsofibration (SSet.opFunctor.{u}.map p) := qcatIsofibration_of_leftFibration _
    have hLiftOp : HasLiftingProperty equivalenceIntervalZeroInclusion.{u} (SSet.opFunctor.{u}.map p) :=
      hQI.liftEquivInterval
    let eJ : SSet.opFunctor.{u}.obj (CategoryTheory.nerve EquivalenceInterval.{u}) ≅
        CategoryTheory.nerve EquivalenceInterval.{u} :=
      { hom :=
          { app := fun U ↦ TypeCat.ofHom fun x ↦
              ({ obj := fun i ↦ x.obj (Fin.rev i)
                 map := fun _ ↦ PUnit.unit
                 map_id := fun _ ↦ rfl
                 map_comp := fun _ _ ↦ rfl } :
                ComposableArrows EquivalenceInterval.{u} U.unop.len)
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro x
              exact CategoryTheory.Functor.ext
                (fun i ↦ by
                  change x.obj (((SimplexCategory.rev.map _).toOrderHom) i.rev) =
                    x.obj (((SimplexCategory.Hom.toOrderHom _) i).rev)
                  simp [SimplexCategory.rev]; rfl)
                (fun _ _ _ ↦ rfl) }
        inv :=
          { app := fun U ↦ TypeCat.ofHom fun x ↦
              ({ obj := fun i ↦ x.obj (Fin.rev i)
                 map := fun _ ↦ PUnit.unit
                 map_id := fun _ ↦ rfl
                 map_comp := fun _ _ ↦ rfl } :
                ComposableArrows EquivalenceInterval.{u} U.unop.len)
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro x
              exact CategoryTheory.Functor.ext
                (fun i ↦ by
                  change x.obj (((SimplexCategory.Hom.toOrderHom _) i.rev)) =
                    x.obj (((SimplexCategory.rev.map _).toOrderHom i).rev)
                  simp [SimplexCategory.rev]; rfl)
                (fun _ _ _ ↦ rfl) }
        hom_inv_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          exact CategoryTheory.Functor.ext (fun i ↦ by change x.obj i.rev.rev = x.obj i; simp)
            (fun _ _ _ ↦ rfl)
        inv_hom_id := by
          apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
          exact CategoryTheory.Functor.ext (fun i ↦ by change x.obj i.rev.rev = x.obj i; simp)
            (fun _ _ _ ↦ rfl) }
    constructor
    intro f g hsq
    have hsqOp : CommSq (deltaZeroOpIso.{u}.hom ≫ SSet.opFunctor.{u}.map f)
        equivalenceIntervalZeroInclusion.{u}
        (SSet.opFunctor.{u}.map p)
        (eJ.inv ≫ SSet.opFunctor.{u}.map g) := ⟨by
      rw [Category.assoc, ← Functor.map_comp, hsq.w, Functor.map_comp, ← Category.assoc,
        ← Category.assoc]
      congr 1⟩
    let lOp : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ SSet.opFunctor.{u}.obj E :=
      hsqOp.lift
    let l : CategoryTheory.nerve EquivalenceInterval.{u} ⟶ E :=
      (SSet.opFunctorCompOpFunctorIso.inv.app (CategoryTheory.nerve EquivalenceInterval.{u})) ≫
        SSet.opFunctor.{u}.map (eJ.hom ≫ lOp) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app E
    refine ⟨⟨l, ?_, ?_⟩⟩
    · apply SSet.yonedaEquiv.injective
      have hinc : equivalenceIntervalZeroInclusion.{u} ≫
          SSet.opFunctorCompOpFunctorIso.inv.app (CategoryTheory.nerve EquivalenceInterval.{u}) ≫
          SSet.opFunctor.{u}.map eJ.hom =
        SSet.opFunctorCompOpFunctorIso.inv.app (Δ[0] : SSet.{u}) ≫
          SSet.opFunctor.{u}.map (deltaZeroOpIso.{u}.inv ≫ equivalenceIntervalZeroInclusion.{u}) := by
        apply SSet.yonedaEquiv.injective
        rfl
      have hL : equivalenceIntervalZeroInclusion.{u} ≫ l = f := by
        dsimp only [l]
        calc equivalenceIntervalZeroInclusion.{u} ≫
              SSet.opFunctorCompOpFunctorIso.inv.app (CategoryTheory.nerve EquivalenceInterval.{u}) ≫
              SSet.opFunctor.{u}.map (eJ.hom ≫ lOp) ≫
              SSet.opFunctorCompOpFunctorIso.hom.app E
            = (equivalenceIntervalZeroInclusion.{u} ≫
                SSet.opFunctorCompOpFunctorIso.inv.app (CategoryTheory.nerve EquivalenceInterval.{u}) ≫
                SSet.opFunctor.{u}.map eJ.hom) ≫
                SSet.opFunctor.{u}.map lOp ≫
                SSet.opFunctorCompOpFunctorIso.hom.app E := by
              rw [Functor.map_comp]; simp only [Category.assoc]
          _ = (SSet.opFunctorCompOpFunctorIso.inv.app (Δ[0] : SSet.{u}) ≫
                SSet.opFunctor.{u}.map (deltaZeroOpIso.{u}.inv ≫ equivalenceIntervalZeroInclusion.{u})) ≫
                SSet.opFunctor.{u}.map lOp ≫
                SSet.opFunctorCompOpFunctorIso.hom.app E := by
              rw [hinc]
          _ = SSet.opFunctorCompOpFunctorIso.inv.app (Δ[0] : SSet.{u}) ≫
                SSet.opFunctor.{u}.map (deltaZeroOpIso.{u}.inv ≫
                  (equivalenceIntervalZeroInclusion.{u} ≫ lOp)) ≫
                SSet.opFunctorCompOpFunctorIso.hom.app E := by
              simp only [Category.assoc]
              rw [← Category.assoc (SSet.opFunctor.{u}.map _), ← Functor.map_comp, Category.assoc]
          _ = SSet.opFunctorCompOpFunctorIso.inv.app (Δ[0] : SSet.{u}) ≫
                SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map f) ≫
                SSet.opFunctorCompOpFunctorIso.hom.app E := by
              rw [hsqOp.fac_left, ← Category.assoc deltaZeroOpIso.{u}.inv, Iso.inv_hom_id,
                Category.id_comp]
          _ = f := by
              have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality f
              simpa [Category.assoc] using
                congrArg (SSet.opFunctorCompOpFunctorIso.inv.app (Δ[0] : SSet.{u}) ≫ ·) hnat
      exact congrArg SSet.yonedaEquiv hL
    · dsimp only [l]
      simp only [Category.assoc]
      have hnp : SSet.opFunctorCompOpFunctorIso.hom.app E ≫ p =
          SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map p) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app B :=
        (SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm
      rw [hnp]
      change SSet.opFunctorCompOpFunctorIso.inv.app (CategoryTheory.nerve EquivalenceInterval.{u}) ≫
          SSet.opFunctor.{u}.map (eJ.hom ≫ lOp) ≫
          SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map p) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app B = g
      rw [← Category.assoc (SSet.opFunctor.{u}.map (eJ.hom ≫ lOp)), ← Functor.map_comp,
        Category.assoc, hsqOp.fac_right, ← Category.assoc eJ.hom, eJ.hom_inv_id, Category.id_comp]
      have hnat := SSet.opFunctorCompOpFunctorIso.hom.naturality g
      simpa [Category.assoc] using
        congrArg (SSet.opFunctorCompOpFunctorIso.inv.app
          (CategoryTheory.nerve EquivalenceInterval.{u}) ≫ ·) hnat

/-- Pulling back a bicategorical equivalence between right fibrations over `B` along any
morphism `f : A ⟶ B` yields a bicategorical equivalence between the pullbacks. -/
theorem isBicategoricalEquivalence_pullback_of_rightFibrations_over_base
    {A B : SSet.QCat.{u}} {E₁ E₂ : SSet.{u}}
    (f : A.obj ⟶ B.obj)
    (p₁ : E₁ ⟶ B.obj) [RightFibration p₁]
    (p₂ : E₂ ⟶ B.obj) [RightFibration p₂]
    (u : E₁ ⟶ E₂) (hu_proj : u ≫ p₂ = p₁)
    (hu_eq :
      have : SSet.Quasicategory E₁ := quasicategory_of_rightFibration p₁
      have : SSet.Quasicategory E₂ := quasicategory_of_rightFibration p₂
      IsBicategoricalEquivalence
        (ObjectProperty.homMk u : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩)) :
    have : RightFibration (pullback.fst f p₁) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback f p₁)
    have : RightFibration (pullback.fst f p₂) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback f p₂)
    have : SSet.Quasicategory (pullback f p₁) := quasicategory_of_rightFibration (pullback.fst f p₁)
    have : SSet.Quasicategory (pullback f p₂) := quasicategory_of_rightFibration (pullback.fst f p₂)
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst f p₁) (pullback.snd f p₁ ≫ u)
          (by rw [Category.assoc, hu_proj, pullback.condition])) :
        (⟨pullback f p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨pullback f p₂, inferInstance⟩) := by
  have : SSet.Quasicategory E₁ := quasicategory_of_rightFibration p₁
  have : SSet.Quasicategory E₂ := quasicategory_of_rightFibration p₂
  have : RightFibration (pullback.fst f p₁) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback f p₁)
  have : RightFibration (pullback.fst f p₂) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback f p₂)
  have : SSet.Quasicategory (pullback f p₁) := quasicategory_of_rightFibration (pullback.fst f p₁)
  have : SSet.Quasicategory (pullback f p₂) := quasicategory_of_rightFibration (pullback.fst f p₂)
  have hres := isBicategoricalEquivalence_pullback_of_isofibrations
    (IsPullback.of_hasPullback f p₁) (IsPullback.of_hasPullback f p₂)
    (qcatIsofibration_of_rightFibration p₁) (qcatIsofibration_of_rightFibration p₂)
    (𝟙 A.obj) u (𝟙 B.obj) (by simp) (by simpa using hu_proj)
    (isBicategoricalEquivalence_of_strictIso (Iso.refl A))
    hu_eq
    (isBicategoricalEquivalence_of_strictIso (Iso.refl B))
  let P₁ : SSet.QCat.{u} := ⟨pullback f p₁, inferInstance⟩
  let P₂ : SSet.QCat.{u} := ⟨pullback f p₂, inferInstance⟩
  have hEq :
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst f p₁) (pullback.snd f p₁ ≫ u)
          (by rw [Category.assoc, hu_proj, pullback.condition])) : P₁ ⟶ P₂) =
      ObjectProperty.homMk
        ((IsPullback.of_hasPullback f p₂).lift (pullback.fst f p₁ ≫ 𝟙 A.obj)
          (pullback.snd f p₁ ≫ u)
          (by rw [Category.comp_id, Category.assoc, hu_proj, pullback.condition])) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext <;> simp
  exact Eq.mp (congrArg IsBicategoricalEquivalence hEq.symm) hres

end VerticalHomotopyAndLeftAnodyneUniqueness

/-! ## Section 2: Unconditional Over-`L` Fibrant-Replacement Equivalence (`E_L ≃ L_{ell x/} ≃ U_L`) -/

section Group1OverLEquivalence

/-- Canonical over-`L` comparison `Ψ_L : E_L ⟶ U_L` from the over-`L` left-fibrant replacement
of `underSliceLeftRoof A W_sat x` to `underSliceLeftRoof L (equivEdgeMarking L.obj) (ell x)`. -/
def underSliceLeftRoofOverLToTargetRoof {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofOverLReplacement ell x ⟶
      underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x) :=
  leftFibrantReplacementLift
    (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x ≫ ell.hom)
    (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    (underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x ≫
      pullback.snd ell.hom
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      have hfst : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫
          pullback.fst ell.hom
            (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
          underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x :=
        pullback.lift_fst _ _ _
      rw [hfst])

@[simp]
lemma underSliceLeftRoofToOverLReplacement_comp_toTargetRoof
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofToOverLReplacement ell x ≫ underSliceLeftRoofOverLToTargetRoof ell x =
      underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫
        pullback.snd ell.hom
          (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
  toLeftFibrantReplacement_comp_lift _ _ _ _

@[simp]
lemma underSliceLeftRoofOverLToTargetRoof_comp_proj
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    underSliceLeftRoofOverLToTargetRoof ell x ≫
        underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x) =
      underSliceLeftRoofOverLReplacementProj ell x :=
  leftFibrantReplacementLift_comp_proj _ _ _ _

/-- Helper: `edgeSourceFiberBasepointHom A.obj x ≫ edgeSourceFiberToUnderSliceLeftRoof A W x ≫
underSliceLeftRoofRightEval A W x = endpointVertex A.obj x`. -/
private lemma underSliceLeftRoof_basepoint_proj
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    edgeSourceFiberBasepointHom A.obj x ≫
        edgeSourceFiberToUnderSliceLeftRoof A W x ≫
        underSliceLeftRoofRightEval A W x =
      endpointVertex A.obj x := by
  rw [edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval A W x]
  exact edgeSourceFiberBasepointHom_comp_target A.obj x

/-- Canonical over-`L` comparison `Φ_L : L_{ell x /} ⟶ E_L` obtained by lifting the basepoint of
`E_L` along the left-anodyne inclusion `Δ[0] ⟶ L_{ell x /}`. -/
def edgeSourceFiberToUnderSliceLeftRoofOverL {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x) ⟶ underSliceLeftRoofOverLReplacement ell x :=
  have : HasLiftingProperty
      (edgeSourceFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (underSliceLeftRoofOverLReplacementProj ell x) :=
    leftAnodyneExtensions_hasLiftingProperty
      (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions L.obj _)
  ({ w := by
      dsimp only [underSliceLeftRoofToOverLReplacement, underSliceLeftRoofOverLReplacementProj]
      rw [Category.assoc, Category.assoc, toLeftFibrantReplacement_comp_proj,
        ← Category.assoc (edgeSourceFiberToUnderSliceLeftRoof A (saturatedEdgeMarking ell) x),
        edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval,
        ← Category.assoc, edgeSourceFiberBasepointHom_comp_target,
        edgeSourceFiberBasepointHom_comp_target]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
      exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x } :
    CommSq
      (edgeSourceFiberBasepointHom A.obj x ≫
        edgeSourceFiberToUnderSliceLeftRoof A (saturatedEdgeMarking ell) x ≫
        underSliceLeftRoofToOverLReplacement ell x)
      (edgeSourceFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (underSliceLeftRoofOverLReplacementProj ell x)
      (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))).lift

@[simp]
lemma edgeSourceFiberToUnderSliceLeftRoofOverL_comp_proj
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    edgeSourceFiberToUnderSliceLeftRoofOverL ell x ≫
        underSliceLeftRoofOverLReplacementProj ell x =
      edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x) :=
  have : HasLiftingProperty
      (edgeSourceFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (underSliceLeftRoofOverLReplacementProj ell x) :=
    leftAnodyneExtensions_hasLiftingProperty
      (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions L.obj _)
  CommSq.fac_right _

lemma edgeSourceFiberBasepointHom_comp_toOverL
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    edgeSourceFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x) ≫
        edgeSourceFiberToUnderSliceLeftRoofOverL ell x =
      edgeSourceFiberBasepointHom A.obj x ≫
        edgeSourceFiberToUnderSliceLeftRoof A (saturatedEdgeMarking ell) x ≫
        underSliceLeftRoofToOverLReplacement ell x :=
  have : HasLiftingProperty
      (edgeSourceFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (underSliceLeftRoofOverLReplacementProj ell x) :=
    leftAnodyneExtensions_hasLiftingProperty
      (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions L.obj _)
  CommSq.fac_left _

/-- Helper: `edgeSourceFiberToUnderSliceLeftRoofOverL ell x ≫ underSliceLeftRoofOverLToTargetRoof ell x`
agrees with `edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) (ell x)` on the
left-anodyne basepoint, hence is a bicategorical equivalence. -/
theorem edgeSourceFiberToUnderSliceLeftRoofOverL_comp_toTargetRoof_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    letI : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
    letI : SSet.Quasicategory (underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (edgeSourceFiberToUnderSliceLeftRoofOverL ell x ≫
          underSliceLeftRoofOverLToTargetRoof ell x) :
        (⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x),
            inferInstance⟩) := by
  let _ : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
  let _ : SSet.Quasicategory (underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_leftFibration
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  let xL := ell.hom.app (op ⦋0⦌) x
  let f : (⟨edgeSourceFiber L.obj xL, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨underSliceLeftRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩ :=
    ObjectProperty.homMk
      (edgeSourceFiberToUnderSliceLeftRoofOverL ell x ≫ underSliceLeftRoofOverLToTargetRoof ell x)
  let g : (⟨edgeSourceFiber L.obj xL, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨underSliceLeftRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩ :=
    ObjectProperty.homMk (edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL)
  refine (isBicategoricalEquivalence_iff_of_leftFibration_agree_on_leftAnodyne
    (p := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)
    (j := edgeSourceFiberBasepointHom L.obj xL)
    (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions L.obj xL)
    (f := f) (g := g) ?_ ?_).2 ?_
  · change (edgeSourceFiberToUnderSliceLeftRoofOverL ell x ≫
        underSliceLeftRoofOverLToTargetRoof ell x) ≫
        underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL =
      edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL ≫
        underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL
    rw [Category.assoc, underSliceLeftRoofOverLToTargetRoof_comp_proj,
      edgeSourceFiberToUnderSliceLeftRoofOverL_comp_proj,
      edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval]
  · change edgeSourceFiberBasepointHom L.obj xL ≫
        edgeSourceFiberToUnderSliceLeftRoofOverL ell x ≫
        underSliceLeftRoofOverLToTargetRoof ell x =
      edgeSourceFiberBasepointHom L.obj xL ≫
        edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL
    rw [← Category.assoc, edgeSourceFiberBasepointHom_comp_toOverL, Category.assoc, Category.assoc,
      underSliceLeftRoofToOverLReplacement_comp_toTargetRoof]
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · have : Mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom).1
      apply MonoidalClosed.uncurry_injective
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨c, t⟩
      have hL1 :
          ((edgeSourceFiberBasepointHom A.obj x ≫
              edgeSourceFiberToUnderSliceLeftRoof A (saturatedEdgeMarking ell) x ≫
                underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                  (saturatedEdgeMarking_inverts ell) x ≫
                pullback.snd ell.hom
                  (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)) ≫
            pullback.snd (endpointVertex L.obj xL)
              ((rightRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₀ L.obj)) ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
          MonoidalClosed.curry (SSet.const x ≫ ell.hom) := by
        have h1 : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
            pullback.snd ell.hom
              (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL) ≫
            pullback.snd (endpointVertex L.obj xL)
              ((rightRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₀ L.obj) ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
            pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A (saturatedEdgeMarking ell)).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            (rightRoofQCatIncl A (saturatedEdgeMarking ell)).hom ≫
            (ihom PullbackCornerShape.{u}).map ell.hom := by
          dsimp only [underSliceLeftRoofToRightPullback, underSliceLeftRoofMap]
          rw [← Category.assoc _ (pullback.snd ell.hom _), pullback.lift_snd,
            ← Category.assoc _ (pullback.snd (endpointVertex L.obj xL) _), pullback.lift_snd,
            Category.assoc]
          rfl
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h1]
        have h2 : edgeSourceFiberToUnderSliceLeftRoof A (saturatedEdgeMarking ell) x ≫
            pullback.snd (endpointVertex A.obj x)
              ((rightRoofToArrow A (saturatedEdgeMarking ell)).hom ≫ internalHomEdgeEval₀ A.obj) ≫
            (rightRoofQCatIncl A (saturatedEdgeMarking ell)).hom =
            edgeSourceFiberToHom A.obj x ≫
              (MonoidalClosed.pre pullbackCornerLeftRetract.{u}).app A.obj := by
          dsimp only [edgeSourceFiberToUnderSliceLeftRoof]
          rw [← Category.assoc, pullback.lift_snd]; rfl
        have h2' :
            edgeSourceFiberToUnderSliceLeftRoof A (saturatedEdgeMarking ell) x ≫
              pullback.snd (endpointVertex A.obj x)
                ((rightRoofToArrow A (saturatedEdgeMarking ell)).hom ≫ internalHomEdgeEval₀ A.obj) ≫
              (rightRoofQCatIncl A (saturatedEdgeMarking ell)).hom ≫
              (ihom PullbackCornerShape.{u}).map ell.hom =
            (edgeSourceFiberToHom A.obj x ≫
              (MonoidalClosed.pre pullbackCornerLeftRetract.{u}).app A.obj) ≫
              (ihom PullbackCornerShape.{u}).map ell.hom := by
          rw [← Category.assoc _ (rightRoofQCatIncl A (saturatedEdgeMarking ell)).hom, ← Category.assoc, h2]
        rw [h2']
        have hbp : edgeSourceFiberBasepointHom A.obj x ≫ edgeSourceFiberToHom A.obj x =
            MonoidalClosed.curry (SSet.const x) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, edgeSourceFiberBasepointHom, Equiv.apply_symm_apply]
          change (edgeSourceFiberToHom A.obj x).app (op ⦋0⦌)
            ((pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x)) _).app (op ⦋0⦌)
              (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) = _
          rw [← types_comp_apply, ← NatTrans.comp_app]
          have hL : pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x))
              (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl) ≫
              edgeSourceFiberToHom A.obj x = MonoidalClosed.curry (SSet.const x) :=
            pullback.lift_snd _ _ _
          rw [hL]; rfl
        rw [← Category.assoc, ← Category.assoc, hbp]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro _; rfl
      have hL2 :
          ((edgeSourceFiberBasepointHom L.obj xL ≫
              edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL) ≫
            pullback.snd (endpointVertex L.obj xL)
              ((rightRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₀ L.obj)) ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
          MonoidalClosed.curry (SSet.const xL) := by
        have h2 : edgeSourceFiberToUnderSliceLeftRoof L (equivEdgeMarking L.obj) xL ≫
            pullback.snd (endpointVertex L.obj xL)
              ((rightRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₀ L.obj) ≫
            (rightRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
            edgeSourceFiberToHom L.obj xL ≫
              (MonoidalClosed.pre pullbackCornerLeftRetract.{u}).app L.obj := by
          dsimp only [edgeSourceFiberToUnderSliceLeftRoof]
          rw [← Category.assoc, pullback.lift_snd]; rfl
        rw [Category.assoc, Category.assoc, h2]
        have hbp : edgeSourceFiberBasepointHom L.obj xL ≫ edgeSourceFiberToHom L.obj xL =
            MonoidalClosed.curry (SSet.const xL) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, edgeSourceFiberBasepointHom, Equiv.apply_symm_apply]
          change (edgeSourceFiberToHom L.obj xL).app (op ⦋0⦌)
            ((pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const xL)) _).app (op ⦋0⦌)
              (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) = _
          rw [← types_comp_apply, ← NatTrans.comp_app]
          have hL : pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const xL))
              (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl) ≫
              edgeSourceFiberToHom L.obj xL = MonoidalClosed.curry (SSet.const xL) :=
            pullback.lift_snd _ _ _
          rw [hL]; rfl
        rw [← Category.assoc, hbp]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [hL1, hL2, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      change ell.hom.app U (A.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x) =
        L.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ell.hom.app (op ⦋0⦌) x)
      exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x
  · exact edgeSourceFiberToUnderSliceLeftRoof_equivMarking_isBicategoricalEquivalence L xL

/-- Helper: `edgeSourceFiberMap p x ≫ edgeSourceFiberTarget B (p x) = edgeSourceFiberTarget A x ≫ p`. -/
private lemma edgeSourceFiberMap_comp_target_fc {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    edgeSourceFiberMap p x ≫ edgeSourceFiberTarget Y (p.app (op ⦋0⦌) x) =
      edgeSourceFiberTarget X x ≫ p := by
  dsimp only [edgeSourceFiberMap, edgeSourceFiberTarget, edgeSourceFiberToHom]
  rw [← Category.assoc, pullback.lift_snd, Category.assoc]
  rfl

/-- Helper: `edgeSourceFiberBasepointHom X x ≫ edgeSourceFiberMap p x = edgeSourceFiberBasepointHom Y (p x)`. -/
private lemma edgeSourceFiberBasepointHom_comp_map_fc {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    edgeSourceFiberBasepointHom X x ≫ edgeSourceFiberMap p x =
      edgeSourceFiberBasepointHom Y (p.app (op ⦋0⦌) x) := by
  have hbp : ∀ {Z : SSet.{u}} (z : Z _⦋0⦌),
      edgeSourceFiberBasepointHom Z z ≫ edgeSourceFiberToHom Z z =
        MonoidalClosed.curry (SSet.const z) := fun {Z} z ↦ by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, edgeSourceFiberBasepointHom, Equiv.apply_symm_apply]
    change (edgeSourceFiberToHom Z z).app (op ⦋0⦌)
      ((pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const z)) _).app (op ⦋0⦌)
        (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) = _
    rw [← types_comp_apply, ← NatTrans.comp_app]
    have hL : pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const z))
        (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl) ≫
        edgeSourceFiberToHom Z z = MonoidalClosed.curry (SSet.const z) :=
      pullback.lift_snd _ _ _
    rw [hL]; rfl
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · change edgeSourceFiberBasepointHom X x ≫ edgeSourceFiberMap p x ≫
        edgeSourceFiberToHom Y (p.app (op ⦋0⦌) x) =
      edgeSourceFiberBasepointHom Y (p.app (op ⦋0⦌) x) ≫
        edgeSourceFiberToHom Y (p.app (op ⦋0⦌) x)
    rw [show edgeSourceFiberMap p x ≫ edgeSourceFiberToHom Y (p.app (op ⦋0⦌) x) =
        edgeSourceFiberToHom X x ≫ (ihom (Δ[1] : SSet.{u})).map p from pullback.lift_snd _ _ _,
      ← Category.assoc, hbp, hbp]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
    exact NatTrans.naturality_apply p (SimplexCategory.const U.unop ⦋0⦌ 0).op x

/-- Helper: `yonedaEquiv (δ i ≫ φ) = X.δ i (yonedaEquiv φ)`. -/
private lemma yonedaEquiv_delta_comp_fc {X : SSet.{u}} {n : ℕ} (i : Fin (n + 2))
    (φ : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    X.δ i (SSet.yonedaEquiv φ) = SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ φ) := by
  rw [SSet.yonedaEquiv_comp]
  change X.map (SimplexCategory.δ i).op (φ.app (op ⦋n + 1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) = _
  rw [← NatTrans.naturality_apply]
  rfl

/-- Helper: curry a map `f : K ⟶ Q` to a vertex map `Δ[0] ⟶ (ihom K).obj Q`. -/
private def curryVertex {K Q : SSet.{u}} (f : K ⟶ Q) : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj Q :=
  MonoidalClosed.curry (CartesianMonoidalCategory.fst K (Δ[0] : SSet.{u}) ≫ f)

private lemma curryVertex_yonedaEquiv {K Q : SSet.{u}} (f : K ⟶ Q) :
    SSet.yonedaEquiv (curryVertex f) =
      SSet.unitHomEquiv ((ihom K).obj Q) (MonoidalClosed.curry' f) := by
  apply ((ihom K).obj Q).unitHomEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  have h1 : ((ihom K).obj Q).unitHomEquiv.symm (SSet.yonedaEquiv (curryVertex f)) =
      (toDeltaZero (𝟙_ SSet.{u})) ≫ curryVertex f := by
    apply ((ihom K).obj Q).unitHomEquiv.injective
    rw [Equiv.apply_symm_apply]; rfl
  rw [h1, MonoidalClosed.uncurry_natural_left, curryVertex, MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨k, t⟩; rfl

private lemma curryVertex_comp_ihomMap {K Q₁ Q₂ : SSet.{u}} (f : K ⟶ Q₁) (g : Q₁ ⟶ Q₂) :
    curryVertex f ≫ (ihom K).map g = curryVertex (f ≫ g) := by
  dsimp only [curryVertex]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, Category.assoc]

private lemma curryVertex_injective {K Q : SSet.{u}} {f g : K ⟶ Q}
    (h : curryVertex f = curryVertex g) : f = g := by
  have h1 := congrArg MonoidalClosed.uncurry h
  rw [curryVertex, curryVertex, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at h1
  have h2 := congrArg (CartesianMonoidalCategory.lift (𝟙 K) (toDeltaZero K) ≫ ·) h1
  simpa [Category.assoc] using h2

/-- Helper: curry a homotopy `H : Δ[1] ⊗ K ⟶ Q` to an edge map `Δ[1] ⟶ (ihom K).obj Q`. -/
private def curryHomotopyEdge {K Q : SSet.{u}} (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) :
    (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q :=
  MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H)

/-- Helper: uncurry an edge map `e : Δ[1] ⟶ (ihom K).obj Q` to a homotopy `Δ[1] ⊗ K ⟶ Q`. -/
private def uncurryHomotopyEdge {K Q : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q) :
    (Δ[1] : SSet.{u}) ⊗ K ⟶ Q :=
  (β_ (Δ[1] : SSet.{u}) K).hom ≫ MonoidalClosed.uncurry e

private lemma curryHomotopyEdge_comp_ihomMap {K Q₁ Q₂ : SSet.{u}}
    (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q₁) (g : Q₁ ⟶ Q₂) :
    curryHomotopyEdge H ≫ (ihom K).map g = curryHomotopyEdge (H ≫ g) := by
  dsimp only [curryHomotopyEdge]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, Category.assoc]

private lemma uncurryHomotopyEdge_comp {K Q₁ Q₂ : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q₁) (g : Q₁ ⟶ Q₂) :
    uncurryHomotopyEdge e ≫ g = uncurryHomotopyEdge (e ≫ (ihom K).map g) := by
  dsimp only [uncurryHomotopyEdge]
  rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right]

private lemma curryHomotopyEdge_zero {K Q : SSet.{u}}
    (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (f : K ⟶ Q)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K) ≫ H = f) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ curryHomotopyEdge H = curryVertex f := by
  dsimp only [curryHomotopyEdge, curryVertex]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, ← h0, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ H) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩
    apply SSet.stdSimplex.ext; intro j
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom j) = 0
    rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv t).toOrderHom j)]; rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩; rfl

private lemma curryHomotopyEdge_one {K Q : SSet.{u}}
    (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (g : K ⟶ Q)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K) ≫ H = g) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ curryHomotopyEdge H = curryVertex g := by
  dsimp only [curryHomotopyEdge, curryVertex]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, ← h1, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ H) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩
    apply SSet.stdSimplex.ext; intro j
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom ((SSet.stdSimplex.objEquiv t).toOrderHom j) = 1
    rw [Fin.eq_zero ((SSet.stdSimplex.objEquiv t).toOrderHom j)]; rfl
  · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro ⟨k, t⟩; rfl

private lemma curryHomotopyEdge_comp_evalAtVertex {K Q : SSet.{u}}
    (H : (Δ[1] : SSet.{u}) ⊗ K ⟶ Q) (y : K _⦋0⦌) :
    curryHomotopyEdge H ≫ internalHomEvaluationAtVertex K Q y =
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H := by
  dsimp only [curryHomotopyEdge, internalHomEvaluationAtVertex]
  have hstep :
      MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H) ≫
          (λ_ ((ihom K).obj Q)).inv ≫ ((SSet.unitHomEquiv K).symm y ⊗ₘ 𝟙 ((ihom K).obj Q)) =
        (λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv K).symm y ▷ (Δ[1] : SSet.{u})) ≫
          (K ◁ MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H)) := by
    rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
      MonoidalCategory.whiskerLeft_comp_tensorHom, Category.comp_id, MonoidalCategory.tensorHom_def]
  calc
    MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H) ≫
        (λ_ ((ihom K).obj Q)).inv ≫
        ((SSet.unitHomEquiv K).symm y ⊗ₘ 𝟙 ((ihom K).obj Q)) ≫ (ihom.ev K).app Q
      = (MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H) ≫
          (λ_ ((ihom K).obj Q)).inv ≫
          ((SSet.unitHomEquiv K).symm y ⊗ₘ 𝟙 ((ihom K).obj Q))) ≫ (ihom.ev K).app Q := by
        simp only [Category.assoc]
    _ = ((λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv K).symm y ▷ (Δ[1] : SSet.{u})) ≫
          (K ◁ MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H))) ≫ (ihom.ev K).app Q := by
        rw [hstep]
    _ = (λ_ (Δ[1] : SSet.{u})).inv ≫
          ((SSet.unitHomEquiv K).symm y ▷ (Δ[1] : SSet.{u})) ≫
          ((K ◁ MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H)) ≫ (ihom.ev K).app Q) := by
        simp only [Category.assoc]
    _ = CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const y) ≫ H := by
        have hev : (K ◁ MonoidalClosed.curry ((β_ K (Δ[1] : SSet.{u})).hom ≫ H)) ≫ (ihom.ev K).app Q =
            (β_ K (Δ[1] : SSet.{u})).hom ≫ H := by
          rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        rw [hev, ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ H) ?_
        apply CartesianMonoidalCategory.hom_ext
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl
        · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro t; rfl

private lemma uncurryHomotopyEdge_zero {K Q : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q) (f : K ⟶ Q)
    (h0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ e = curryVertex f) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K) ≫
        uncurryHomotopyEdge e = f := by
  dsimp only [uncurryHomotopyEdge]
  have hLift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K) ≫
      (β_ (Δ[1] : SSet.{u}) K).hom =
      CartesianMonoidalCategory.lift (𝟙 K) (toDeltaZero K) ≫
        (K ◁ SSet.stdSimplex.δ (1 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k; rfl
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k
      apply SSet.stdSimplex.ext; intro j; rfl
  rw [← Category.assoc, hLift, Category.assoc, ← MonoidalClosed.uncurry_natural_left, h0,
    curryVertex, MonoidalClosed.uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
    Category.id_comp]

private lemma uncurryHomotopyEdge_one {K Q : SSet.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Q) (g : K ⟶ Q)
    (h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ e = curryVertex g) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K) ≫
        uncurryHomotopyEdge e = g := by
  dsimp only [uncurryHomotopyEdge]
  have hLift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K) ≫
      (β_ (Δ[1] : SSet.{u}) K).hom =
      CartesianMonoidalCategory.lift (𝟙 K) (toDeltaZero K) ≫
        (K ◁ SSet.stdSimplex.δ (0 : Fin 2)) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k; rfl
    · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro k
      apply SSet.stdSimplex.ext; intro j; rfl
  rw [← Category.assoc, hLift, Category.assoc, ← MonoidalClosed.uncurry_natural_left, h1,
    curryVertex, MonoidalClosed.uncurry_curry, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
    Category.id_comp]

private lemma uncurryHomotopyEdge_const {K Q : SSet.{u}} (f : K ⟶ Q) :
    uncurryHomotopyEdge
        (SSet.yonedaEquiv.symm
          (SSet.Edge.id (SSet.yonedaEquiv (curryVertex f))).edge) =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) K ≫ f := by
  dsimp only [uncurryHomotopyEdge]
  have hId : SSet.yonedaEquiv.symm
      (SSet.Edge.id (SSet.yonedaEquiv (curryVertex f))).edge =
      toDeltaZero (Δ[1] : SSet.{u}) ≫ curryVertex f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      Subsingleton.elim _ _
    change ((ihom K).obj Q).map (SimplexCategory.σ (0 : Fin 1)).op
        ((curryVertex f).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
      ((curryVertex f).app (op ⦋1⦌)) (SSet.yonedaEquiv (toDeltaZero (Δ[1] : SSet.{u})))
    rw [← hconst, ← NatTrans.naturality_apply (curryVertex f)]
    congr 1
  rw [hId, MonoidalClosed.uncurry_natural_left, curryVertex,
    MonoidalClosed.uncurry_curry]
  apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨t, k⟩; rfl

/-- Helper: endpoint `0` of `underSliceLeftRoofHomotopy A W x` is `𝟙`. -/
private lemma underSliceLeftRoofHomotopy_zero
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
        (𝟙 (underSliceLeftRoof A W x)) ≫
        underSliceLeftRoofHomotopy A W x =
      𝟙 (underSliceLeftRoof A W x) := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [underSliceLeftRoofHomotopy, Category.assoc, pullback.lift_snd, Category.id_comp]
    have hlift :
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
            (𝟙 (underSliceLeftRoof A W x)) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
            ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) =
        pullback.snd (endpointVertex A.obj x)
            ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
            (𝟙 (rightRoofQCat A W).obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
      · simp
    rw [← Category.assoc, hlift, Category.assoc, rightRoofHomotopy_at_zero, Category.comp_id]

/-- Helper: endpoint `1` of `underSliceLeftRoofHomotopy A W x` is `rRoof ≫ iRoof`. -/
private lemma underSliceLeftRoofHomotopy_one
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 (underSliceLeftRoof A W x)) ≫
        underSliceLeftRoofHomotopy A W x =
      underSliceLeftRoofToEdgeSourceFiber A W x ≫ edgeSourceFiberToUnderSliceLeftRoof A W x := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [underSliceLeftRoofHomotopy, edgeSourceFiberToUnderSliceLeftRoof,
      Category.assoc, pullback.lift_snd]
    have hlift :
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
            (𝟙 (underSliceLeftRoof A W x)) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
            ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)) =
        pullback.snd (endpointVertex A.obj x)
            ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
            (𝟙 (rightRoofQCat A W).obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
      · simp
    rw [← Category.assoc, hlift, Category.assoc, rightRoofHomotopy_at_one]
    have hfac : underSliceLeftRoofToEdgeSourceFiber A W x ≫ edgeSourceFiberToHom A.obj x =
      pullback.snd (endpointVertex A.obj x)
        ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj) ≫
        (rightRoofToArrow A W).hom := pullback.lift_snd _ _ _
    rw [← Category.assoc, hfac, Category.assoc]
    rfl

/-- Helper: `castEndpoints` preserves `.edge`. -/
private lemma castEndpoints_edge_fc {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (h1 : x' = x) (h2 : y' = y) (e : SSet.Edge x y) :
    (e.castEndpoints h1 h2).edge = e.edge := by
  subst h1; subst h2; rfl

/-- Abstract helper: `curryHomotopyEdge H` is an equivalence edge in `(ihom K).obj Q` whenever
every vertex track `H(-, y)` is an equivalence edge in `Q`. -/
private lemma curryHomotopyEdge_isEquivalence_of_pointwise
    {K Q : SSet.QCat.{u}}
    (H : (Δ[1] : SSet.{u}) ⊗ K.obj ⟶ Q.obj) (f g : K ⟶ Q)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K.obj) ≫ H = f.hom)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K.obj) ≫ H = g.hom)
    (hpt : ∀ y : K.obj _⦋0⦌,
      EdgeIsEquivalence (SSet.Edge.mk' (H.app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          K.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))) :
    EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv (curryHomotopyEdge H))) := by
  let eHMap := curryHomotopyEdge H
  let v0 := SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' f.hom)
  let v1 := SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)
  have hsrc : ((ihom K.obj).obj Q.obj).δ 1 (SSet.yonedaEquiv eHMap) = v0 := by
    rw [yonedaEquiv_delta_comp_fc 1 eHMap, curryHomotopyEdge_zero H f.hom h0, curryVertex_yonedaEquiv]
  have htgt : ((ihom K.obj).obj Q.obj).δ 0 (SSet.yonedaEquiv eHMap) = v1 := by
    rw [yonedaEquiv_delta_comp_fc 0 eHMap, curryHomotopyEdge_one H g.hom h1, curryVertex_yonedaEquiv]
  let eH : SSet.Edge v0 v1 := SSet.Edge.mk (SSet.yonedaEquiv eHMap) hsrc htgt
  have heH : EdgeIsEquivalence eH := by
    refine internalHomPointwiseEquivalence (K := K) (Q := Q) (f := f) (g := g) eH fun y ↦ ?_
    have htrack : (internalHomEdgeApp eH y).edge =
        H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
          K.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) := by
      dsimp only [internalHomEdgeApp]
      rw [castEndpoints_edge_fc]
      change (internalHomEvaluationAtVertex K.obj Q.obj y).app (op ⦋1⦌) (SSet.yonedaEquiv eHMap) = _
      rw [← SSet.yonedaEquiv_comp]
      dsimp only [eHMap]
      rw [curryHomotopyEdge_comp_evalAtVertex H y]
      rfl
    exact edgeIsEquivalence_of_edge_eq_fc (internalHomEdgeApp eH y)
      (SSet.Edge.mk' (H.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        K.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))
      htrack (hpt y)
  exact edgeIsEquivalence_of_edge_eq_fc _ eH rfl heH

/-- Helper: the curried homotopy edge `eH := curryHomotopyEdge (HU ≫ pU ≫ ell.hom)` is an
equivalence edge in `(ihom U_A).obj L.obj`. -/
private lemma underSliceLeftRoof_eH_isEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    EdgeIsEquivalence
      (SSet.Edge.mk' (SSet.yonedaEquiv
        (curryHomotopyEdge
          (underSliceLeftRoofHomotopy A (saturatedEdgeMarking ell) x ≫
            underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x ≫ ell.hom)))) := by
  let W := saturatedEdgeMarking ell
  let UA := underSliceLeftRoof A W x
  let pU : UA ⟶ A.obj := underSliceLeftRoofRightEval A W x
  let rRoof : UA ⟶ edgeSourceFiber A.obj x := underSliceLeftRoofToEdgeSourceFiber A W x
  let HU : (Δ[1] : SSet.{u}) ⊗ UA ⟶ UA := underSliceLeftRoofHomotopy A W x
  have : SSet.InnerFibration pU :=
    (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x).innerFibration
  have : SSet.Quasicategory UA := SSet.quasicategory_of_innerFibration pU
  let UAQ : SSet.QCat.{u} := ⟨UA, inferInstance⟩
  let f0Q : UAQ ⟶ L := ObjectProperty.homMk (pU ≫ ell.hom)
  let f1Q : UAQ ⟶ L := ObjectProperty.homMk (rRoof ≫ edgeSourceFiberTarget A.obj x ≫ ell.hom)
  have hrRoof_proj : rRoof ≫ edgeSourceFiberToUnderSliceLeftRoof A W x ≫ pU ≫ ell.hom =
      rRoof ≫ edgeSourceFiberTarget A.obj x ≫ ell.hom := by
    rw [← Category.assoc (edgeSourceFiberToUnderSliceLeftRoof A W x),
      edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval]
  refine curryHomotopyEdge_isEquivalence_of_pointwise (K := UAQ) (Q := L)
    (HU ≫ pU ≫ ell.hom) f0Q f1Q
    (by rw [← Category.assoc, underSliceLeftRoofHomotopy_zero, Category.id_comp]; rfl)
    (by rw [← Category.assoc, underSliceLeftRoofHomotopy_one, Category.assoc, hrRoof_proj]; rfl)
    fun y ↦ ?_
  have hW_track : W.marked (pU.app (op ⦋1⦌)
      (HU.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UA.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y))) := by
    let pSnd := pullback.snd (endpointVertex A.obj x)
      ((rightRoofToArrow A W).hom ≫ internalHomEdgeEval₀ A.obj)
    have hHU_snd : HU ≫ pSnd = ((Δ[1] : SSet.{u}) ◁ pSnd) ≫ rightRoofHomotopy A W :=
      pullback.lift_snd _ _ _
    have hnat : pSnd.app (op ⦋1⦌) (UA.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) =
        (rightRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (pSnd.app (op ⦋0⦌) y) :=
      NatTrans.naturality_apply pSnd (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
    have hR : (rightRoofEdgeMarking A W).marked
        ((rightRoofHomotopy A W).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (rightRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              (pSnd.app (op ⦋0⦌) y))) :=
      rightRoofHomotopy_marked A W (pSnd.app (op ⦋0⦌) y)
    have hpU_eq : pU = pSnd ≫ rightRoofEvalRight A W := rfl
    let ptUA : ((Δ[1] : SSet.{u}) ⊗ UA) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UA.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)
    have hpt_eq : pSnd.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUA) =
        (rightRoofHomotopy A W).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (rightRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              (pSnd.app (op ⦋0⦌) y)) := by
      have hc := ConcreteCategory.congr_hom
        (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ UA ⟶ (rightRoofQCat A W).obj ↦ φ.app (op ⦋1⦌))
          hHU_snd) ptUA
      change pSnd.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUA) =
        (rightRoofHomotopy A W).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            pSnd.app (op ⦋1⦌) (UA.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)) at hc
      rw [hnat] at hc
      exact hc
    have heval : rightRoofEvalRight A W =
        (rightRoofQCatIncl A W).hom ≫
          internalHomEvaluationAtVertex PullbackCornerShape.{u} A.obj
            (pullbackCornerRightInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex0) := by
      unfold rightRoofEvalRight
      refine congrArg ((rightRoofQCatIncl A W).hom ≫ ·) ?_
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
      change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
          (pullbackCornerRightInclusion.{u}.app U (SSet.stdSimplex.const 1 0 U),
            SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
          (PullbackCornerShape.{u}.map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (pullbackCornerRightInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex0),
            SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
      have hnatP := (NatTrans.naturality_apply pullbackCornerRightInclusion.{u}
        (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex0).symm
      rw [hnatP]
      rfl
    have hmarked_right := hR (pullbackCornerRightInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex0)
    change W.marked (pU.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUA))
    rw [hpU_eq]
    change W.marked ((rightRoofEvalRight A W).app (op ⦋1⦌) (pSnd.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUA)))
    rw [hpt_eq, heval]
    exact hmarked_right
  have hell_eq : EdgeIsEquivalence ((SSet.Edge.mk' (pU.app (op ⦋1⦌)
      (HU.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UA.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))).map ell.hom) :=
    saturatedEdgeMarking_inverts ell _ hW_track
  exact edgeIsEquivalence_of_edge_eq_fc _
    ((SSet.Edge.mk' (pU.app (op ⦋1⦌)
      (HU.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UA.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))).map ell.hom)
    rfl hell_eq

/-- Abstract horn-cancellation helper for a `LeftFibration q : E ⟶ B`:
given an equivalence edge `e : Δ[1] ⟶ B` with `v0 = d₁ e`, `v1 = d₀ e`,
- `K0Φ : Δ[1] ⟶ E` over `e` from `f0` to `g0`,
- `Hvr : Δ[1] ⟶ E` vertical over `id v1` from `g0` to `h0`,
- `K2 : Δ[1] ⟶ E` over `e` from `f1` to `h0`,
produces a vertical edge `V : Δ[1] ⟶ E` over `id v0` from `f0` to `f1`. -/
private lemma leftFibration_verticalEdge_from_two_lifts
    {E B : SSet.{u}} (q : E ⟶ B) [LeftFibration q] [SSet.Quasicategory B]
    (e : (Δ[1] : SSet.{u}) ⟶ B)
    (v0 v1 : B _⦋0⦌)
    (he0 : B.δ 1 (SSet.yonedaEquiv e) = v0) (he1 : B.δ 0 (SSet.yonedaEquiv e) = v1)
    (he_equiv : EdgeIsEquivalence (SSet.Edge.mk (SSet.yonedaEquiv e) he0 he1))
    (f0 g0 h0 f1 : (Δ[0] : SSet.{u}) ⟶ E)
    (K0Φ Hvr K2 : (Δ[1] : SSet.{u}) ⟶ E)
    (hK0_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K0Φ = f0)
    (hK0_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K0Φ = g0)
    (hK0_proj : K0Φ ≫ q = e)
    (hH_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ Hvr = g0)
    (hH_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ Hvr = h0)
    (hH_proj : Hvr ≫ q = SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫ e)
    (hK2_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K2 = f1)
    (hK2_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K2 = h0)
    (hK2_proj : K2 ≫ q = e)
    (hf1_proj : q.app (op ⦋0⦌) (SSet.yonedaEquiv f1) = v0) :
    ∃ V : (Δ[1] : SSet.{u}) ⟶ E,
      SSet.stdSimplex.δ (1 : Fin 2) ≫ V = f0 ∧
      SSet.stdSimplex.δ (0 : Fin 2) ≫ V = f1 ∧
      V ≫ q = SSet.yonedaEquiv.symm (SSet.Edge.id v0).edge := by
  let s1e : (Δ[2] : SSet.{u}) ⟶ B := SSet.stdSimplex.σ (1 : Fin 2) ≫ e
  have hδ2σ1 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ1σ1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ1δ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ0δ1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ1δ0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ0δ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  obtain ⟨σ1, hσ1_2, hσ1_0, hσ1_proj⟩ :=
    LeftFibration.liftHorn₂₁ q K0Φ Hvr (hK0_tgt.trans hH_src.symm) s1e
      (by rw [hK0_proj]; dsimp only [s1e]; rw [← Category.assoc, hδ2σ1, Category.id_comp])
      hH_proj
  let K1 : (Δ[1] : SSet.{u}) ⟶ E := SSet.stdSimplex.δ (1 : Fin 3) ≫ σ1
  have hK1_proj : K1 ≫ q = e := by
    dsimp only [K1]; rw [Category.assoc, hσ1_proj]; dsimp only [s1e]
    rw [← Category.assoc, hδ1σ1, Category.id_comp]
  have hK1_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K1 = f0 := by
    dsimp only [K1]; rw [← Category.assoc, hδ1δ1, Category.assoc, hσ1_2, hK0_src]
  have hK1_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K1 = h0 := by
    dsimp only [K1]; rw [← Category.assoc, hδ0δ1, Category.assoc, hσ1_0, hH_tgt]
  let eEdge : SSet.Edge v0 v1 := SSet.Edge.mk (SSet.yonedaEquiv e) he0 he1
  let dInv := Truncated.inverseTriangleDataOfEdgeIsEquivalence eEdge he_equiv
  let rightTri : SSet.Edge.CompStruct eEdge (SSet.Edge.ofTruncated dInv.inverse) (SSet.Edge.id v0) :=
    SSet.Edge.CompStruct.ofTruncated dInv.rightTriangle
  let triMap : (Δ[2] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm rightTri.simplex
  have htri_2 : SSet.stdSimplex.δ (2 : Fin 3) ≫ triMap = e := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 2 triMap]
    simp [triMap, eEdge]
  have htri_1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ triMap =
      SSet.yonedaEquiv.symm (SSet.Edge.id v0).edge := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 1 triMap]
    simp [triMap]
  let id_f1 : (Δ[1] : SSet.{u}) ⟶ E :=
    SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.yonedaEquiv f1)).edge
  have hid_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ id_f1 = f1 := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 1 id_f1]
    simpa [id_f1] using (SSet.Edge.id (SSet.yonedaEquiv f1)).src_eq
  have hid_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ id_f1 = f1 := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 0 id_f1]
    simpa [id_f1] using (SSet.Edge.id (SSet.yonedaEquiv f1)).tgt_eq
  have hid_proj : id_f1 ≫ q = SSet.stdSimplex.δ (1 : Fin 3) ≫ triMap := by
    rw [htri_1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    simp only [id_f1, Equiv.apply_symm_apply]
    change q.app (op ⦋1⦌) (E.map (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv f1)) =
      B.map (SimplexCategory.σ (0 : Fin 1)).op v0
    rw [NatTrans.naturality_apply, hf1_proj]
  obtain ⟨σ2, hσ2_2, hσ2_1, hσ2_proj⟩ :=
    LeftFibration.liftHorn₂₀ q K2 id_f1 (hK2_src.trans hid_src.symm) triMap
      (hK2_proj.trans htri_2.symm) hid_proj
  let K2_inv : (Δ[1] : SSet.{u}) ⟶ E := SSet.stdSimplex.δ (0 : Fin 3) ≫ σ2
  have hK2inv_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K2_inv = h0 := by
    dsimp only [K2_inv]; rw [← Category.assoc, hδ1δ0, Category.assoc, hσ2_2, hK2_tgt]
  have hK2inv_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K2_inv = f1 := by
    dsimp only [K2_inv]; rw [← Category.assoc, hδ0δ0, Category.assoc, hσ2_1, hid_tgt]
  have hK2inv_proj : K2_inv ≫ q = SSet.stdSimplex.δ (0 : Fin 3) ≫ triMap := by
    dsimp only [K2_inv]; rw [Category.assoc, hσ2_proj]
  obtain ⟨σ3, hσ3_2, hσ3_0, hσ3_proj⟩ :=
    LeftFibration.liftHorn₂₁ q K1 K2_inv (hK1_tgt.trans hK2inv_src.symm) triMap
      (hK1_proj.trans htri_2.symm) hK2inv_proj
  refine ⟨SSet.stdSimplex.δ (1 : Fin 3) ≫ σ3, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hδ1δ1, Category.assoc, hσ3_2, hK1_src]
  · rw [← Category.assoc, hδ0δ1, Category.assoc, hσ3_0, hK2inv_tgt]
  · rw [Category.assoc, hσ3_proj, htri_1]

/-- Abstract left-quasi-inverse construction for a map `ΦL : Lx ⟶ EL` between left fibrations
over a quasicategory `L` given a left-anodyne `iL : UA ⟶ EL`, a homotopy `HU : Δ[1] ⊗ UA ⟶ UA`
whose projection to `L` is an equivalence edge, and a vertical homotopy from `targetMap ≫ ΦL`
to `g1 ≫ iL`. Keeping `UA, EL, Lx` abstract prevents kernel unfolding of `leftFibrantReplacement`. -/
private lemma leftFibration_exists_left_quasiInverse_homotopy
    {L : SSet.QCat.{u}} {UA EL Lx : SSet.{u}}
    {pL : EL ⟶ L.obj} [LeftFibration pL]
    {q0 : Lx ⟶ L.obj} [LeftFibration q0]
    (iL : UA ⟶ EL) (hiL : leftAnodyneExtensions iL)
    (ΦL : Lx ⟶ EL) (hΦL : ΦL ≫ pL = q0)
    (HU : (Δ[1] : SSet.{u}) ⊗ UA ⟶ UA) (g1 : UA ⟶ UA)
    (hHU0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 UA) ≫ HU = 𝟙 UA)
    (hHU1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 UA) ≫ HU = g1)
    (targetMap : UA ⟶ Lx) (htarget_proj : targetMap ≫ q0 = g1 ≫ iL ≫ pL)
    (heH_equiv_raw : EdgeIsEquivalence
      (SSet.Edge.mk' (SSet.yonedaEquiv (curryHomotopyEdge (HU ≫ iL ≫ pL)))))
    (Hvert_r_hom : (Δ[1] : SSet.{u}) ⊗ UA ⟶ EL)
    (hHvr0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 UA) ≫ Hvert_r_hom =
      targetMap ≫ ΦL)
    (hHvr1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 UA) ≫ Hvert_r_hom =
      g1 ≫ iL)
    (hHvr_proj : Hvert_r_hom ≫ pL =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) UA ≫ targetMap ≫ q0) :
    ∃ (τ : EL ⟶ Lx) (HExt : (Δ[1] : SSet.{u}) ⊗ EL ⟶ EL),
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 EL) ≫ HExt = τ ≫ ΦL ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 EL) ≫ HExt = 𝟙 EL ∧
      HExt ≫ pL = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) EL ≫ (τ ≫ ΦL) ≫ pL := by
  let eHMap : (Δ[1] : SSet.{u}) ⟶ (ihom UA).obj L.obj := curryHomotopyEdge (HU ≫ iL ≫ pL)
  let v0L : ((ihom UA).obj L.obj) _⦋0⦌ := SSet.yonedaEquiv (curryVertex (iL ≫ pL))
  let v1L : ((ihom UA).obj L.obj) _⦋0⦌ := SSet.yonedaEquiv (curryVertex (g1 ≫ iL ≫ pL))
  have heH_src : ((ihom UA).obj L.obj).δ 1 (SSet.yonedaEquiv eHMap) = v0L := by
    rw [yonedaEquiv_delta_comp_fc 1 eHMap,
      curryHomotopyEdge_zero (HU ≫ iL ≫ pL) (iL ≫ pL)
        (by rw [← Category.assoc, hHU0, Category.id_comp])]
  have heH_tgt : ((ihom UA).obj L.obj).δ 0 (SSet.yonedaEquiv eHMap) = v1L := by
    rw [yonedaEquiv_delta_comp_fc 0 eHMap,
      curryHomotopyEdge_one (HU ≫ iL ≫ pL) (g1 ≫ iL ≫ pL)
        (by rw [← Category.assoc, hHU1])]
  let eH : SSet.Edge v0L v1L := SSet.Edge.mk (SSet.yonedaEquiv eHMap) heH_src heH_tgt
  have heH_equiv : EdgeIsEquivalence eH :=
    edgeIsEquivalence_of_edge_eq_fc eH (SSet.Edge.mk' (SSet.yonedaEquiv eHMap)) rfl heH_equiv_raw
  let targetVert : ((ihom UA).obj Lx) _⦋0⦌ := SSet.yonedaEquiv (curryVertex targetMap)
  have htarget_v : ((ihom UA).map q0).app (op ⦋0⦌) targetVert = v1L := by
    dsimp only [targetVert, v1L]
    rw [← SSet.yonedaEquiv_comp, curryVertex_comp_ihomMap, htarget_proj]
  have : SSet.Quasicategory ((ihom UA).obj L.obj) := inferInstance
  obtain ⟨k0Simp, hk0_tgt, hk0_proj⟩ :=
    LeftFibration.exists_equivalence_lift_target ((ihom UA).map q0) targetVert
      (eH.castEndpoints rfl htarget_v)
      (edgeIsEquivalence_of_edge_eq_fc _ eH (castEndpoints_edge_fc rfl htarget_v eH) heH_equiv)
  let K0 : (Δ[1] : SSet.{u}) ⟶ (ihom UA).obj Lx := SSet.yonedaEquiv.symm k0Simp
  let σ : UA ⟶ Lx :=
    CartesianMonoidalCategory.lift (𝟙 UA) (toDeltaZero UA) ≫
      MonoidalClosed.uncurry (SSet.stdSimplex.δ (1 : Fin 2) ≫ K0)
  have hK0_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K0 = curryVertex σ := by
    apply MonoidalClosed.uncurry_injective
    rw [curryVertex, MonoidalClosed.uncurry_curry]
    dsimp only [σ]; rw [← Category.assoc]
    have hfst : CartesianMonoidalCategory.fst UA (Δ[0] : SSet.{u}) ≫
        CartesianMonoidalCategory.lift (𝟙 UA) (toDeltaZero UA) = 𝟙 (UA ⊗ (Δ[0] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    rw [hfst, Category.id_comp]
  have hK0_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K0 = curryVertex targetMap := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 0 K0, Equiv.apply_symm_apply]
    exact hk0_tgt
  have hK0_proj : K0 ≫ (ihom UA).map q0 = eHMap := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hk0_proj.trans (castEndpoints_edge_fc rfl htarget_v eH)
  have hσ_proj : σ ≫ q0 = iL ≫ pL := by
    have h1 := congrArg (SSet.stdSimplex.δ (1 : Fin 2) ≫ ·) hK0_proj
    rw [← Category.assoc, hK0_src, curryVertex_comp_ihomMap] at h1
    have h2 : SSet.stdSimplex.δ (1 : Fin 2) ≫ eHMap = curryVertex (iL ≫ pL) :=
      curryHomotopyEdge_zero (HU ≫ iL ≫ pL) (iL ≫ pL)
        (by rw [← Category.assoc, hHU0, Category.id_comp])
    rw [h2] at h1
    exact curryVertex_injective h1
  have : HasLiftingProperty iL q0 := leftAnodyneExtensions_hasLiftingProperty hiL
  let sqτ : CommSq σ iL q0 pL := ⟨hσ_proj⟩
  let τ : EL ⟶ Lx := sqτ.lift
  have hiL_τ : iL ≫ τ = σ := sqτ.fac_left
  have hτ_proj : τ ≫ q0 = pL := sqτ.fac_right
  let Hvert_r : (Δ[1] : SSet.{u}) ⟶ (ihom UA).obj EL := curryHomotopyEdge Hvert_r_hom
  have hHvert_r0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ Hvert_r = curryVertex (targetMap ≫ ΦL) :=
    curryHomotopyEdge_zero _ _ hHvr0
  have hHvert_r1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ Hvert_r = curryVertex (g1 ≫ iL) :=
    curryHomotopyEdge_one _ _ hHvr1
  have hHvert_r_proj : Hvert_r ≫ (ihom UA).map pL =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫ eHMap := by
    rw [curryHomotopyEdge_comp_ihomMap, hHvr_proj]
    have hbase : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) ≫ eHMap =
        toDeltaZero (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (0 : Fin 2) ≫ eHMap := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hbase]
    have h1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ eHMap = curryVertex (g1 ≫ iL ≫ pL) :=
      curryHomotopyEdge_one (HU ≫ iL ≫ pL) _ (by rw [← Category.assoc, hHU1])
    rw [h1]
    apply MonoidalClosed.uncurry_injective
    rw [curryHomotopyEdge, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      curryVertex, MonoidalClosed.uncurry_curry, htarget_proj]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, t⟩
    rfl
  let K2 : (Δ[1] : SSet.{u}) ⟶ (ihom UA).obj EL := curryHomotopyEdge (HU ≫ iL)
  obtain ⟨V, hV_src, hV_tgt0, hV_proj⟩ :=
    leftFibration_verticalEdge_from_two_lifts ((ihom UA).map pL) eHMap v0L v1L
      heH_src heH_tgt heH_equiv
      (curryVertex (iL ≫ τ ≫ ΦL)) (curryVertex (targetMap ≫ ΦL))
      (curryVertex (g1 ≫ iL)) (curryVertex iL)
      (K0 ≫ (ihom UA).map ΦL) Hvert_r K2
      (by rw [← Category.assoc, hK0_src, curryVertex_comp_ihomMap, ← Category.assoc iL, hiL_τ])
      (by rw [← Category.assoc, hK0_tgt, curryVertex_comp_ihomMap])
      (by rw [Category.assoc, ← Functor.map_comp, hΦL, hK0_proj])
      hHvert_r0 hHvert_r1 hHvert_r_proj
      (curryHomotopyEdge_zero (HU ≫ iL) iL (by rw [← Category.assoc, hHU0, Category.id_comp]))
      (curryHomotopyEdge_one (HU ≫ iL) (g1 ≫ iL) (by rw [← Category.assoc, hHU1]))
      (by rw [curryHomotopyEdge_comp_ihomMap, Category.assoc])
      (by dsimp only [v0L]; rw [← SSet.yonedaEquiv_comp, curryVertex_comp_ihomMap])
  have hV_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ V = curryVertex (iL ≫ 𝟙 EL) := by
    rw [Category.comp_id]; exact hV_tgt0
  let HV : (Δ[1] : SSet.{u}) ⊗ UA ⟶ EL := uncurryHomotopyEdge V
  have hHV_proj : HV ≫ pL =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) UA ≫ iL ≫ (τ ≫ ΦL) ≫ pL := by
    rw [uncurryHomotopyEdge_comp, hV_proj, uncurryHomotopyEdge_const,
      Category.assoc, hΦL, hτ_proj]
  obtain ⟨HExt, _, hHExt0, hHExt1, hHExt_proj⟩ :=
    leftFibration_verticalHomotopy_extend_of_leftAnodyne (p := pL) hiL
      (f := τ ≫ ΦL) (g := 𝟙 EL)
      (by rw [Category.assoc, hΦL, hτ_proj, Category.id_comp])
      HV
      (uncurryHomotopyEdge_zero V (iL ≫ τ ≫ ΦL) hV_src)
      (uncurryHomotopyEdge_one V (iL ≫ 𝟙 EL) hV_tgt)
      hHV_proj
  exact ⟨τ, HExt, hHExt0, hHExt1, hHExt_proj⟩

/-- **Unconditional Over-`L` Equivalence Theorem (Group 1)**:
for EVERY morphism of quasicategories `ell : A ⟶ L` and EVERY vertex `x : A.obj _⦋0⦌`, BOTH
`edgeSourceFiberToUnderSliceLeftRoofOverL ell x : L_{ell x /} ⟶ E_L` and
`underSliceLeftRoofOverLToTargetRoof ell x : E_L ⟶ U_L` are bicategorical equivalences! -/
theorem underSliceLeftRoofOverL_equivalences
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    letI : SSet.Quasicategory (edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x))
    letI : SSet.Quasicategory (underSliceLeftRoofOverLReplacement ell x) :=
      quasicategory_of_leftFibration (underSliceLeftRoofOverLReplacementProj ell x)
    letI : SSet.Quasicategory (underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_leftFibration
        (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
        (ObjectProperty.homMk (edgeSourceFiberToUnderSliceLeftRoofOverL ell x) :
          (⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨underSliceLeftRoofOverLReplacement ell x, inferInstance⟩) ∧
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceLeftRoofOverLToTargetRoof ell x) :
          (⟨underSliceLeftRoofOverLReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨underSliceLeftRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x),
              inferInstance⟩) := by
  let xL := ell.hom.app (op ⦋0⦌) x
  let EL := underSliceLeftRoofOverLReplacement ell x
  let pL : EL ⟶ L.obj := underSliceLeftRoofOverLReplacementProj ell x
  let Lx := edgeSourceFiber L.obj xL
  let UL := underSliceLeftRoof L (equivEdgeMarking L.obj) xL
  have : SSet.Quasicategory Lx := quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj xL)
  have : SSet.Quasicategory EL := quasicategory_of_leftFibration pL
  have : SSet.Quasicategory UL :=
    quasicategory_of_leftFibration (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL)
  let LxQ : SSet.QCat.{u} := ⟨Lx, inferInstance⟩
  let ELQ : SSet.QCat.{u} := ⟨EL, inferInstance⟩
  let ULQ : SSet.QCat.{u} := ⟨UL, inferInstance⟩
  let ΦLQ : LxQ ⟶ ELQ := ObjectProperty.homMk (edgeSourceFiberToUnderSliceLeftRoofOverL ell x)
  let ΨLQ : ELQ ⟶ ULQ := ObjectProperty.homMk (underSliceLeftRoofOverLToTargetRoof ell x)
  let W := saturatedEdgeMarking ell
  let UA := underSliceLeftRoof A W x
  let pU : UA ⟶ A.obj := underSliceLeftRoofRightEval A W x
  let iL : UA ⟶ EL := underSliceLeftRoofToOverLReplacement ell x
  let rRoof : UA ⟶ edgeSourceFiber A.obj x := underSliceLeftRoofToEdgeSourceFiber A W x
  let iRoof : edgeSourceFiber A.obj x ⟶ UA := edgeSourceFiberToUnderSliceLeftRoof A W x
  let ΦL : Lx ⟶ EL := edgeSourceFiberToUnderSliceLeftRoofOverL ell x
  have hiLpL : iL ≫ pL = pU ≫ ell.hom := toLeftFibrantReplacement_comp_proj _
  obtain ⟨Hvert, hHvert0, hHvert1, hHvert_proj⟩ :=
    leftFibration_verticalHomotopy_of_agree_on_leftAnodyne (p := pL)
      (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions A.obj x)
      (f := edgeSourceFiberMap ell.hom x ≫ ΦL) (g := iRoof ≫ iL)
      (by
        rw [Category.assoc, edgeSourceFiberToUnderSliceLeftRoofOverL_comp_proj,
          edgeSourceFiberMap_comp_target_fc, Category.assoc, hiLpL,
          ← Category.assoc, edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval])
      (by
        rw [← Category.assoc, edgeSourceFiberBasepointHom_comp_map_fc]
        exact edgeSourceFiberBasepointHom_comp_toOverL ell x)
  obtain ⟨τ, HExt, hHExt0, hHExt1, hHExt_proj⟩ :=
    leftFibration_exists_left_quasiInverse_homotopy (L := L)
      (pL := pL) (q0 := edgeSourceFiberTarget L.obj xL)
      iL (toLeftFibrantReplacement_leftAnodyne (pU ≫ ell.hom))
      ΦL (edgeSourceFiberToUnderSliceLeftRoofOverL_comp_proj ell x)
      (underSliceLeftRoofHomotopy A W x) (rRoof ≫ iRoof)
      (underSliceLeftRoofHomotopy_zero A W x)
      (underSliceLeftRoofHomotopy_one A W x)
      (rRoof ≫ edgeSourceFiberMap ell.hom x)
      (by
        rw [Category.assoc, edgeSourceFiberMap_comp_target_fc, Category.assoc, hiLpL,
          ← Category.assoc iRoof, edgeSourceFiberToUnderSliceLeftRoof_comp_rightEval])
      (by rw [hiLpL]; exact underSliceLeftRoof_eH_isEquivalence ell x)
      (((Δ[1] : SSet.{u}) ◁ rRoof) ≫ Hvert)
      (by
        have hlift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 UA) ≫
            ((Δ[1] : SSet.{u}) ◁ rRoof) =
            rRoof ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
              (𝟙 (edgeSourceFiber A.obj x)) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
          · simp
        rw [← Category.assoc, hlift, Category.assoc, hHvert0, ← Category.assoc])
      (by
        have hlift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 UA) ≫
            ((Δ[1] : SSet.{u}) ◁ rRoof) =
            rRoof ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
              (𝟙 (edgeSourceFiber A.obj x)) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
          · simp
        rw [← Category.assoc, hlift, Category.assoc, hHvert1, Category.assoc])
      (by
        rw [Category.assoc, hHvert_proj, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          Category.assoc, edgeSourceFiberToUnderSliceLeftRoofOverL_comp_proj, Category.assoc])
  let τQ : ELQ ⟶ LxQ := ObjectProperty.homMk τ
  let _ : Category (ELQ ⟶ ELQ) := SSet.QCat.bicategory.homCategory ELQ ELQ
  let hτΦ : τQ ≫ ΦLQ ≅ 𝟙 ELQ :=
    twoIso_of_verticalHomotopy_leftFibration (p := pL) (f := τQ ≫ ΦLQ) (g := 𝟙 ELQ)
      HExt hHExt0 hHExt1 hHExt_proj
  have hComp : IsBicategoricalEquivalence (ΦLQ ≫ ΨLQ) :=
    edgeSourceFiberToUnderSliceLeftRoofOverL_comp_toTargetRoof_isBicategoricalEquivalence ell x
  obtain ⟨hΦ, hΨ, _⟩ :=
    isBicategoricalEquivalence_of_left_quasiInverse_and_comp ΦLQ ΨLQ τQ hτΦ hComp
  exact ⟨hΦ, hΨ⟩

end Group1OverLEquivalence

/-! ## Section 2b: Unconditional Over-`L` Fibrant-Replacement Equivalence (Group 2: `R_{/ell x} ≃ E_R ≃ U_R`) -/

section Group2OverLEquivalence

/-- Canonical isomorphism `(X ⊗ Y).op ≅ X.op ⊗ Y.op` in `SSet`. -/
private def opTensorIso_fc (X Y : SSet.{u}) :
    (X ⊗ Y).op ≅ X.op ⊗ Y.op where
  hom := CartesianMonoidalCategory.lift
    (SSet.opFunctor.{u}.map (CartesianMonoidalCategory.fst X Y))
    (SSet.opFunctor.{u}.map (CartesianMonoidalCategory.snd X Y))
  inv :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        (SSet.opObjEquiv.symm p.1, SSet.opObjEquiv.symm p.2)
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext U x
    exact Prod.ext rfl rfl
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · ext U p; rfl
    · ext U p; rfl

/-- Whiskering a right-anodyne map `j : X ⟶ Y` on the left by any simplicial set `K` is
right-anodyne. -/
lemma rightAnodyneExtensions_whiskerLeft (K : SSet.{u}) {X Y : SSet.{u}}
    {j : X ⟶ Y} (hj : UnderSliceFibrantReplacement.rightAnodyneExtensions j) :
    UnderSliceFibrantReplacement.rightAnodyneExtensions (K ◁ j) := by
  have hj' : leftAnodyneExtensions (SSet.opFunctor.{u}.map j) :=
    (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op j).1 hj
  apply (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op (K ◁ j)).2
  have hLA : leftAnodyneExtensions (K.op ◁ SSet.opFunctor.{u}.map j) :=
    leftAnodyneExtensions_whiskerLeft K.op hj'
  have hArrIso : Arrow.mk (SSet.opFunctor.{u}.map (K ◁ j)) ≅
      Arrow.mk (K.op ◁ SSet.opFunctor.{u}.map j) :=
    Arrow.isoMk (opTensorIso_fc K X) (opTensorIso_fc K Y) (by
      apply CartesianMonoidalCategory.hom_ext <;> ext U p <;> rfl)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff hArrIso).2 hLA

/-- Pushout-product of any monomorphism `i : A ⟶ B` with a right-anodyne map `j : X ⟶ Y` is
right-anodyne. -/
lemma rightAnodyneExtensions_pushoutObjObjι
    {A B X Y : SSet.{u}} {i : A ⟶ B} {j : X ⟶ Y} [Mono i]
    (sq : (MonoidalCategory.curriedTensor SSet.{u}).PushoutObjObj i j)
    (hj : UnderSliceFibrantReplacement.rightAnodyneExtensions j) :
    UnderSliceFibrantReplacement.rightAnodyneExtensions sq.ι := by
  have hj' : leftAnodyneExtensions (SSet.opFunctor.{u}.map j) :=
    (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op j).1 hj
  apply (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op sq.ι).2
  have : Mono (SSet.opFunctor.{u}.map i) := inferInstance
  let sqOp := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
    (SSet.opFunctor.{u}.map i) (SSet.opFunctor.{u}.map j)
  have hsqOp : leftAnodyneExtensions sqOp.ι :=
    leftAnodyneExtensions_pushoutObjObjι sqOp hj'
  have hpo : IsPushout
      (SSet.opFunctor.{u}.map (i ▷ X))
      (SSet.opFunctor.{u}.map (A ◁ j))
      (SSet.opFunctor.{u}.map sq.inl)
      (SSet.opFunctor.{u}.map sq.inr) :=
    Functor.map_isPushout SSet.opFunctor.{u} sq.isPushout
  let eLeft : SSet.opFunctor.{u}.obj sq.pt ≅ sqOp.pt :=
    { hom := hpo.desc ((opTensorIso_fc B X).hom ≫ sqOp.inl) ((opTensorIso_fc A Y).hom ≫ sqOp.inr) (by
        have h1 : SSet.opFunctor.{u}.map (i ▷ X) ≫ (opTensorIso_fc B X).hom =
            (opTensorIso_fc A X).hom ≫ (SSet.opFunctor.{u}.map i ▷ X.op) := by
          apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl
        have h2 : SSet.opFunctor.{u}.map (A ◁ j) ≫ (opTensorIso_fc A Y).hom =
            (opTensorIso_fc A X).hom ≫ (A.op ◁ SSet.opFunctor.{u}.map j) := by
          apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (SSet.opFunctor.{u}.map (A ◁ j)),
          h2, Category.assoc]
        exact congrArg ((opTensorIso_fc A X).hom ≫ ·) sqOp.isPushout.w)
      inv := sqOp.isPushout.desc
        ((opTensorIso_fc B X).inv ≫ SSet.opFunctor.{u}.map sq.inl)
        ((opTensorIso_fc A Y).inv ≫ SSet.opFunctor.{u}.map sq.inr) (by
          have h1 : (SSet.opFunctor.{u}.map i ▷ X.op) ≫ (opTensorIso_fc B X).inv =
              (opTensorIso_fc A X).inv ≫ SSet.opFunctor.{u}.map (i ▷ X) := by
            ext U p; exact Prod.ext rfl rfl
          have h2 : (A.op ◁ SSet.opFunctor.{u}.map j) ≫ (opTensorIso_fc A Y).inv =
              (opTensorIso_fc A X).inv ≫ SSet.opFunctor.{u}.map (A ◁ j) := by
            ext U p; exact Prod.ext rfl rfl
          change (SSet.opFunctor.{u}.map i ▷ X.op) ≫
              ((opTensorIso_fc B X).inv ≫ SSet.opFunctor.{u}.map sq.inl) =
            (A.op ◁ SSet.opFunctor.{u}.map j) ≫
              ((opTensorIso_fc A Y).inv ≫ SSet.opFunctor.{u}.map sq.inr)
          rw [← Category.assoc, h1, Category.assoc,
            ← Category.assoc (A.op ◁ SSet.opFunctor.{u}.map j), h2, Category.assoc, hpo.w])
      hom_inv_id := by
        apply hpo.hom_ext
        · rw [hpo.inl_desc_assoc, Category.assoc, sqOp.isPushout.inl_desc,
            Iso.hom_inv_id_assoc, Category.comp_id]
        · rw [hpo.inr_desc_assoc, Category.assoc, sqOp.isPushout.inr_desc,
            Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        apply sqOp.isPushout.hom_ext
        · rw [sqOp.isPushout.inl_desc_assoc, Category.assoc, hpo.inl_desc,
            Iso.inv_hom_id_assoc, Category.comp_id]
        · rw [sqOp.isPushout.inr_desc_assoc, Category.assoc, hpo.inr_desc,
            Iso.inv_hom_id_assoc, Category.comp_id] }
  have hiso : Arrow.mk (SSet.opFunctor.{u}.map sq.ι) ≅ Arrow.mk sqOp.ι :=
    Arrow.isoMk eLeft (opTensorIso_fc B Y) (by
      dsimp only [Arrow.mk_hom]
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc, Category.assoc, sqOp.inl_ι, ← Functor.map_comp_assoc, sq.inl_ι]
        apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl
      · rw [hpo.inr_desc_assoc, Category.assoc, sqOp.inr_ι, ← Functor.map_comp_assoc, sq.inr_ι]
        apply CartesianMonoidalCategory.hom_ext <;> ext U x <;> rfl)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff hiso).2 hsqOp

/-- For any simplicial set `K` and any `RightFibration p : E ⟶ B`, the induced map
`(ihom K).map p : (ihom K).obj E ⟶ (ihom K).obj B` is a `RightFibration`. -/
instance rightFibration_ihom_map (K : SSet.{u}) {E B : SSet.{u}}
    (p : E ⟶ B) [RightFibration p] :
    RightFibration ((ihom K).map p) := by
  refine ⟨fun A C g hg ↦ ?_⟩
  rw [← (ihom.adjunction K).hasLiftingProperty_iff]
  have hiRA : UnderSliceFibrantReplacement.rightAnodyneExtensions g :=
    fun _ _ _ hp ↦ hp g hg
  exact rightAnodyneExtensions_hasLiftingProperty (rightAnodyneExtensions_whiskerLeft K hiRA) p

/-- **Vertical Homotopy Extension along a Right-Anodyne Inclusion** (exact dual of
`leftFibration_verticalHomotopy_extend_of_leftAnodyne`). -/
theorem rightFibration_verticalHomotopy_extend_of_rightAnodyne
    {K X E B : SSet.{u}} {p : E ⟶ B} [RightFibration p]
    {j : K ⟶ X} (hj : UnderSliceFibrantReplacement.rightAnodyneExtensions j)
    {f g : X ⟶ E} (hproj : f ≫ p = g ≫ p)
    (H_K : (Δ[1] : SSet.{u}) ⊗ K ⟶ E)
    (hH_K0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 K) ≫ H_K = j ≫ f)
    (hH_K1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 K) ≫ H_K = j ≫ g)
    (hH_Kproj : H_K ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) K ≫ j ≫ f ≫ p) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ X ⟶ E,
      ((Δ[1] : SSet.{u}) ◁ j) ≫ H = H_K ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ H = f ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = g ∧
      H ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p := by
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u})
      (SSet.boundary.{u} 1).ι j
  have hsq : UnderSliceFibrantReplacement.rightAnodyneExtensions sq.ι :=
    rightAnodyneExtensions_pushoutObjObjι sq hj
  have : HasLiftingProperty sq.ι p := rightAnodyneExtensions_hasLiftingProperty hsq p
  let topRight : ((SSet.boundary.{u} 1 : SSet.{u}) ⊗ X) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun ⟨s, x⟩ ↦
        if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U x else g.app U x
      naturality := fun U V φ ↦ by
        ext ⟨s, x⟩
        dsimp only [types_comp_apply]
        have hconst : SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map φ s).1) 0 =
            SSet.stdSimplex.asOrderHom s.1 0 := by
          change SSet.stdSimplex.asOrderHom s.1 (φ.unop.toOrderHom 0) =
            SSet.stdSimplex.asOrderHom s.1 0
          exact boundaryOne_const_asOrderHom_fc s (φ.unop.toOrderHom 0)
        change (if SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map φ s).1) 0 = 0
            then f.app V (X.map φ x) else g.app V (X.map φ x)) =
          E.map φ (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U x else g.app U x)
        rw [hconst]
        by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
        · simp only [h0, ↓reduceIte]
          exact ConcreteCategory.congr_hom (f.naturality φ) x
        · simp only [h0, ↓reduceIte]
          exact ConcreteCategory.congr_hom (g.naturality φ) x }
  have hcompat :
      (((MonoidalCategory.curriedTensor SSet.{u}).map (SSet.boundary.{u} 1).ι).app K) ≫ H_K =
        (((MonoidalCategory.curriedTensor SSet.{u}).obj (SSet.boundary.{u} 1 : SSet.{u})).map j) ≫
          topRight := by
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, k⟩
    change H_K.app U (s.1, k) =
      if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U (j.app U k) else g.app U (j.app U k)
    by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
    · simp only [h0, ↓reduceIte]
      have hs0 : s.1 = (SSet.const stdSimplex1Vertex0).app U k := by
        apply SSet.stdSimplex.ext; intro i
        exact (boundaryOne_const_asOrderHom_fc s i).trans h0
      rw [hs0]
      exact ConcreteCategory.congr_hom
        (congrArg (fun φ : K ⟶ E ↦ φ.app U) hH_K0) k
    · simp only [h0, ↓reduceIte]
      have h1 : SSet.stdSimplex.asOrderHom s.1 0 = 1 := Fin.eq_one_of_ne_zero _ h0
      have hs1 : s.1 = (SSet.const stdSimplex1Vertex1).app U k := by
        apply SSet.stdSimplex.ext; intro i
        exact (boundaryOne_const_asOrderHom_fc s i).trans h1
      rw [hs1]
      exact ConcreteCategory.congr_hom
        (congrArg (fun φ : K ⟶ E ↦ φ.app U) hH_K1) k
  let topMap : sq.pt ⟶ E := sq.isPushout.desc H_K topRight hcompat
  have hsqComm :
      CommSq topMap sq.ι p (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p) :=
    ⟨by
      apply sq.isPushout.hom_ext
      · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc]
        change H_K ≫ p =
          ((Δ[1] : SSet.{u}) ◁ j) ≫ CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p
        rw [CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        exact hH_Kproj
      · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
        apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨s, x⟩
        change p.app U (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then f.app U x else g.app U x) =
          p.app U (f.app U x)
        by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
        · simp only [h0, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
          exact (ConcreteCategory.congr_hom
            (congrArg (fun φ : X ⟶ B ↦ φ.app U) hproj) x).symm⟩
  refine ⟨hsqComm.lift, ?_, ?_, ?_, hsqComm.fac_right⟩
  · change ((MonoidalCategory.curriedTensor SSet.{u}).obj (Δ[1] : SSet.{u})).map j ≫ hsqComm.lift = H_K
    rw [← sq.inl_ι, Category.assoc, hsqComm.fac_left, sq.isPushout.inl_desc]
  · let v0 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          ⟨(SSet.stdSimplex.δ (1 : Fin 2)).app U s, by
            intro hsurj; obtain ⟨i, hi⟩ := hsurj 1
            have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
            have : (Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 1 := hi
            rw [hs] at this; exact absurd this (by decide)⟩
        naturality := fun U V φ ↦ by
          ext s; apply Subtype.ext
          exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ (1 : Fin 2)).naturality φ) s }
    have hv0_ι : v0 ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (1 : Fin 2) := rfl
    have hfactor : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v0) (𝟙 X) ≫ sq.inr ≫ sq.ι := by
      rw [sq.inr_ι]
      change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v0) (𝟙 X) ≫ ((SSet.boundary.{u} 1).ι ▷ X)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, hv0_ι]
        ext U x; apply SSet.stdSimplex.ext; intro i; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hfactor, Category.assoc, Category.assoc, hsqComm.fac_left, sq.isPushout.inr_desc]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 0 then f.app U x else g.app U x) = f.app U x
    have hval : SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 0 := rfl
    simp [hval]
  · let v1 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          ⟨(SSet.stdSimplex.δ (0 : Fin 2)).app U s, by
            intro hsurj; obtain ⟨i, hi⟩ := hsurj 0
            have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
            have : (Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 0 := hi
            rw [hs] at this; exact absurd this (by decide)⟩
        naturality := fun U V φ ↦ by
          ext s; apply Subtype.ext
          exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ (0 : Fin 2)).naturality φ) s }
    have hv1_ι : v1 ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (0 : Fin 2) := rfl
    have hfactor : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v1) (𝟙 X) ≫ sq.inr ≫ sq.ι := by
      rw [sq.inr_ι]
      change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) =
        CartesianMonoidalCategory.lift (toDeltaZero X ≫ v1) (𝟙 X) ≫ ((SSet.boundary.{u} 1).ι ▷ X)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, hv1_ι]
        ext U x; apply SSet.stdSimplex.ext; intro i; rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hfactor, Category.assoc, Category.assoc, hsqComm.fac_left, sq.isPushout.inr_desc]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro x
    change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 0 then f.app U x else g.app U x) = g.app U x
    have hval : SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 2)).app U
        ((toDeltaZero X).app U x)) 0 = 1 := rfl
    simp [hval]

/-- **Vertical Homotopy Uniqueness on a Right-Anodyne Subcomplex**. -/
theorem rightFibration_verticalHomotopy_of_agree_on_rightAnodyne
    {K X E B : SSet.{u}} {p : E ⟶ B} [RightFibration p]
    {j : K ⟶ X} (hj : UnderSliceFibrantReplacement.rightAnodyneExtensions j)
    {f g : X ⟶ E} (hproj : f ≫ p = g ≫ p) (hagree : j ≫ f = j ≫ g) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ X ⟶ E,
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X) ≫ H = f ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = g ∧
      H ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X ≫ f ≫ p := by
  obtain ⟨H, _, h0, h1, hp⟩ :=
    rightFibration_verticalHomotopy_extend_of_rightAnodyne (p := p) hj hproj
      (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) K ≫ j ≫ f)
      (by rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp])
      (by rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp, hagree])
      (by simp [Category.assoc])
  exact ⟨H, h0, h1, hp⟩

/-- Any vertical homotopy `H : Δ[1] ⊗ X ⟶ E` into a `RightFibration p : E ⟶ B` over a
quasicategory `B` induces a 2-isomorphism `f ≅ g` in `SSet.QCat`. -/
noncomputable def twoIso_of_verticalHomotopy_rightFibration
    {X E B : SSet.QCat.{u}} {p : E.obj ⟶ B.obj} [RightFibration p]
    {f g : X ⟶ E} (H : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ E.obj)
    (hH0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 X.obj) ≫ H = f.hom)
    (hH1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X.obj) ≫ H = g.hom)
    (hHproj : H ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) X.obj ≫ f.hom ≫ p) :
    letI : Category (X ⟶ E) := SSet.QCat.bicategory.homCategory X E
    f ≅ g :=
  twoIsoOfPointwiseEquivHomotopy H hH0 hH1 fun z ↦ by
    apply RightFibration.edgeIsEquivalence_of_map p
    let pt : ((Δ[1] : SSet.{u}) ⊗ X.obj) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    have h1 : p.app (op ⦋1⦌) (H.app (op ⦋1⦌) pt) =
        (f.hom ≫ p).app (op ⦋1⦌) (X.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) :=
      ConcreteCategory.congr_hom
        (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ X.obj ⟶ B.obj ↦ φ.app (op ⦋1⦌)) hHproj) pt
    have h2 : p.app (op ⦋1⦌) (H.app (op ⦋1⦌) pt) =
        B.obj.map (SimplexCategory.σ (0 : Fin 1)).op ((f.hom ≫ p).app (op ⦋0⦌) z) := by
      have hconst : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
        Subsingleton.elim _ _
      rw [h1, ← hconst]
      exact ConcreteCategory.congr_hom ((f.hom ≫ p).naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) z
    exact edgeIsEquivalence_of_edge_eq_fc _ (SSet.Edge.id ((f.hom ≫ p).app (op ⦋0⦌) z)) h2
      (edgeIsEquivalence_id ((f.hom ≫ p).app (op ⦋0⦌) z))

/-- If two maps `f g : X ⟶ E` into a `RightFibration p : E ⟶ B` over a quasicategory `B`
agree over `B` and on a right-anodyne map `j : K ⟶ X`, then `IsBicategoricalEquivalence f ↔
IsBicategoricalEquivalence g`. -/
theorem isBicategoricalEquivalence_iff_of_rightFibration_agree_on_rightAnodyne
    {K : SSet.{u}} {X E B : SSet.QCat.{u}} {p : E.obj ⟶ B.obj} [RightFibration p]
    {j : K ⟶ X.obj} (hj : UnderSliceFibrantReplacement.rightAnodyneExtensions j)
    {f g : X ⟶ E} (hproj : f.hom ≫ p = g.hom ≫ p) (hagree : j ≫ f.hom = j ≫ g.hom) :
    IsBicategoricalEquivalence f ↔ IsBicategoricalEquivalence g := by
  obtain ⟨H, hH0, hH1, hHproj⟩ :=
    rightFibration_verticalHomotopy_of_agree_on_rightAnodyne (p := p) hj hproj hagree
  let _ : Category (X ⟶ E) := SSet.QCat.bicategory.homCategory X E
  let α : f ≅ g := twoIso_of_verticalHomotopy_rightFibration (p := p) H hH0 hH1 hHproj
  exact ⟨fun hf ↦ isBicategoricalEquivalence_of_twoIso α hf,
    fun hg ↦ isBicategoricalEquivalence_of_twoIso α.symm hg⟩

/-- Canonical basepoint `Δ[0] ⟶ edgeTargetFiber Q x` corresponding to `id_x`. -/
def edgeTargetFiberBasepointHom (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ edgeTargetFiber Q x :=
  pullback.lift (𝟙 (Δ[0] : SSet.{u})) (MonoidalClosed.curry (SSet.const x))
    (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl)

@[simp]
lemma edgeTargetFiberBasepointHom_comp_toHom (Q : SSet.{u}) (x : Q _⦋0⦌) :
    edgeTargetFiberBasepointHom Q x ≫ edgeTargetFiberToHom Q x =
      MonoidalClosed.curry (SSet.const x) :=
  pullback.lift_snd _ _ _

@[simp]
lemma edgeTargetFiberBasepointHom_comp_source (Q : SSet.{u}) (x : Q _⦋0⦌) :
    edgeTargetFiberBasepointHom Q x ≫ edgeTargetFiberSource Q x = endpointVertex Q x := by
  dsimp only [edgeTargetFiberSource]
  rw [← Category.assoc, edgeTargetFiberBasepointHom_comp_toHom]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]; rfl

/-- `edgeTargetFiberBasepointHom Q x : Δ[0] ⟶ edgeTargetFiber Q x` is right-anodyne (exact
opposite of `edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions`). -/
theorem edgeTargetFiberBasepointHom_mem_rightAnodyneExtensions (Q : SSet.{u}) (x : Q _⦋0⦌) :
    UnderSliceFibrantReplacement.rightAnodyneExtensions (edgeTargetFiberBasepointHom Q x) := by
  apply (UnderSliceBasepointAnodyne.rightAnodyneExtensions_iff_leftAnodyneExtensions_op _).2
  let isoΔ0 : (Δ[0] : SSet.{u}).op ≅ (Δ[0] : SSet.{u}) := SSet.stdSimplex.opIso ⦋0⦌
  have hEval1 : (ihomDelta1OpIso Q).hom ≫ internalHomEdgeEval₀ Q.op =
      SSet.opFunctor.map (internalHomEdgeEval₁ Q) := ihomDelta1OpHom_comp_eval0 Q
  have hPt : isoΔ0.hom ≫ endpointVertex Q.op (SSet.opObjEquiv.symm x) =
      SSet.opFunctor.map (endpointVertex Q x) := by
    ext U s; rfl
  have hpbOp : IsPullback
      (SSet.opFunctor.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)))
      (SSet.opFunctor.map (edgeTargetFiberToHom Q x))
      (SSet.opFunctor.map (endpointVertex Q x))
      (SSet.opFunctor.map (internalHomEdgeEval₁ Q)) :=
    (IsPullback.of_hasPullback (endpointVertex Q x) (internalHomEdgeEval₁ Q)).map SSet.opFunctor
  have hpbIso : IsPullback
      (SSet.opFunctor.map (pullback.fst (endpointVertex Q x) (internalHomEdgeEval₁ Q)) ≫ isoΔ0.hom)
      (SSet.opFunctor.map (edgeTargetFiberToHom Q x) ≫ (ihomDelta1OpIso Q).hom)
      (endpointVertex Q.op (SSet.opObjEquiv.symm x))
      (internalHomEdgeEval₀ Q.op) :=
    IsPullback.of_iso hpbOp (Iso.refl _) isoΔ0 (ihomDelta1OpIso Q) (Iso.refl _)
      (by simp) (by simp) (by simp [hPt]) (by simp [hEval1])
  let eObj : SSet.opFunctor.obj (edgeTargetFiber Q x) ≅
      edgeSourceFiber Q.op (SSet.opObjEquiv.symm x) :=
    hpbIso.isoPullback
  have hArrIso : Arrow.mk (SSet.opFunctor.{u}.map (edgeTargetFiberBasepointHom Q x)) ≅
      Arrow.mk (edgeSourceFiberBasepointHom Q.op (SSet.opObjEquiv.symm x)) :=
    Arrow.isoMk isoΔ0 eObj (by
      apply pullback.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · dsimp only [eObj]
        change (isoΔ0.hom ≫ edgeSourceFiberBasepointHom Q.op (SSet.opObjEquiv.symm x)) ≫
            edgeSourceFiberToHom Q.op (SSet.opObjEquiv.symm x) =
          (SSet.opFunctor.map (edgeTargetFiberBasepointHom Q x) ≫
            hpbIso.isoPullback.hom) ≫ edgeSourceFiberToHom Q.op (SSet.opObjEquiv.symm x)
        rw [Category.assoc, Category.assoc]
        have hpbSnd : hpbIso.isoPullback.hom ≫ edgeSourceFiberToHom Q.op (SSet.opObjEquiv.symm x) =
            SSet.opFunctor.map (edgeTargetFiberToHom Q x) ≫ (ihomDelta1OpIso Q).hom :=
          IsPullback.isoPullback_hom_snd hpbIso
        rw [hpbSnd, ← Category.assoc (SSet.opFunctor.map (edgeTargetFiberBasepointHom Q x)),
          ← SSet.opFunctor.map_comp, edgeTargetFiberBasepointHom_comp_toHom]
        have hbp : edgeSourceFiberBasepointHom Q.op (SSet.opObjEquiv.symm x) ≫
            edgeSourceFiberToHom Q.op (SSet.opObjEquiv.symm x) =
            MonoidalClosed.curry (SSet.const (SSet.opObjEquiv.symm x)) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, edgeSourceFiberBasepointHom, Equiv.apply_symm_apply]
          change (edgeSourceFiberToHom Q.op (SSet.opObjEquiv.symm x)).app (op ⦋0⦌)
            ((pullback.lift (𝟙 (Δ[0] : SSet.{u}))
              (MonoidalClosed.curry (SSet.const (SSet.opObjEquiv.symm x))) _).app (op ⦋0⦌)
              (SSet.stdSimplex.const 0 0 (op ⦋0⦌))) = _
          rw [← types_comp_apply, ← NatTrans.comp_app]
          have hL : pullback.lift (𝟙 (Δ[0] : SSet.{u}))
              (MonoidalClosed.curry (SSet.const (SSet.opObjEquiv.symm x)))
              (by apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]; rfl) ≫
              edgeSourceFiberToHom Q.op (SSet.opObjEquiv.symm x) =
              MonoidalClosed.curry (SSet.const (SSet.opObjEquiv.symm x)) :=
            pullback.lift_snd _ _ _
          rw [hL]; rfl
        rw [hbp]
        rw [← Iso.eq_inv_comp]
        apply SSet.yonedaEquiv.injective
        rfl)
  exact (leftAnodyneExtensions.arrow_mk_iso_iff hArrIso).2
    (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions Q.op (SSet.opObjEquiv.symm x))

private lemma edgeTargetFiberMap_comp_source_fc {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    UnderSliceLeftRoofFactorization.edgeTargetFiberMap p x ≫
        edgeTargetFiberSource Y (p.app (op ⦋0⦌) x) =
      edgeTargetFiberSource X x ≫ p := by
  dsimp only [UnderSliceLeftRoofFactorization.edgeTargetFiberMap, edgeTargetFiberSource,
    edgeTargetFiberToHom]
  rw [← Category.assoc, pullback.lift_snd, Category.assoc]
  rfl

private lemma edgeTargetFiberBasepointHom_comp_map_fc {X Y : SSet.{u}} (p : X ⟶ Y) (x : X _⦋0⦌) :
    edgeTargetFiberBasepointHom X x ≫ UnderSliceLeftRoofFactorization.edgeTargetFiberMap p x =
      edgeTargetFiberBasepointHom Y (p.app (op ⦋0⦌) x) := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · change edgeTargetFiberBasepointHom X x ≫ UnderSliceLeftRoofFactorization.edgeTargetFiberMap p x ≫
        edgeTargetFiberToHom Y (p.app (op ⦋0⦌) x) =
      edgeTargetFiberBasepointHom Y (p.app (op ⦋0⦌) x) ≫
        edgeTargetFiberToHom Y (p.app (op ⦋0⦌) x)
    rw [show UnderSliceLeftRoofFactorization.edgeTargetFiberMap p x ≫
        edgeTargetFiberToHom Y (p.app (op ⦋0⦌) x) =
        edgeTargetFiberToHom X x ≫ (ihom (Δ[1] : SSet.{u})).map p from pullback.lift_snd _ _ _,
      ← Category.assoc, edgeTargetFiberBasepointHom_comp_toHom,
      edgeTargetFiberBasepointHom_comp_toHom]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
    exact NatTrans.naturality_apply p (SimplexCategory.const U.unop ⦋0⦌ 0).op x

/-- Canonical over-`L` comparison `Ψ_R : E_R ⟶ U_R` from the over-`L` right-fibrant replacement
of `overSliceRightRoof A W_sat x` to `overSliceRightRoof L (equivEdgeMarking L.obj) (ell x)`. -/
def overSliceRightRoofOverLToTargetRoof {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoofOverLReplacement ell x ⟶
      overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x) :=
  rightFibrantReplacementLift
    (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x ≫ ell.hom)
    (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    (overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x ≫
      pullback.snd ell.hom
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)))
    (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      have hfst : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫
          pullback.fst ell.hom
            (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) =
          overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x :=
        pullback.lift_fst _ _ _
      rw [hfst])

@[simp]
lemma overSliceRightRoofToOverLReplacement_comp_toTargetRoof
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoofToOverLReplacement ell x ≫ overSliceRightRoofOverLToTargetRoof ell x =
      overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
          (saturatedEdgeMarking_inverts ell) x ≫
        pullback.snd ell.hom
          (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
  toRightFibrantReplacement_comp_lift _ _ _ _

@[simp]
lemma overSliceRightRoofOverLToTargetRoof_comp_proj
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    overSliceRightRoofOverLToTargetRoof ell x ≫
        overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x) =
      overSliceRightRoofOverLReplacementProj ell x :=
  rightFibrantReplacementLift_comp_proj _ _ _ _

/-- Canonical over-`L` comparison `Φ_R : L_{/ ell x} ⟶ E_R` obtained by lifting the basepoint of
`E_R` along the right-anodyne inclusion `Δ[0] ⟶ L_{/ ell x}`. -/
def edgeTargetFiberToOverSliceRightRoofOverL {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x) ⟶ overSliceRightRoofOverLReplacement ell x :=
  have : HasLiftingProperty
      (edgeTargetFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (overSliceRightRoofOverLReplacementProj ell x) :=
    rightAnodyneExtensions_hasLiftingProperty
      (edgeTargetFiberBasepointHom_mem_rightAnodyneExtensions L.obj _) _
  ({ w := by
      dsimp only [overSliceRightRoofToOverLReplacement, overSliceRightRoofOverLReplacementProj]
      rw [Category.assoc, Category.assoc, toRightFibrantReplacement_comp_proj,
        ← Category.assoc (edgeTargetFiberToOverSliceRightRoof A (saturatedEdgeMarking ell) x),
        edgeTargetFiberToOverSliceRightRoof_comp_leftEval,
        ← Category.assoc, edgeTargetFiberBasepointHom_comp_source,
        edgeTargetFiberBasepointHom_comp_source]
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _
      exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x } :
    CommSq
      (edgeTargetFiberBasepointHom A.obj x ≫
        edgeTargetFiberToOverSliceRightRoof A (saturatedEdgeMarking ell) x ≫
        overSliceRightRoofToOverLReplacement ell x)
      (edgeTargetFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (overSliceRightRoofOverLReplacementProj ell x)
      (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))).lift

@[simp]
lemma edgeTargetFiberToOverSliceRightRoofOverL_comp_proj
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    edgeTargetFiberToOverSliceRightRoofOverL ell x ≫
        overSliceRightRoofOverLReplacementProj ell x =
      edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x) :=
  have : HasLiftingProperty
      (edgeTargetFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (overSliceRightRoofOverLReplacementProj ell x) :=
    rightAnodyneExtensions_hasLiftingProperty
      (edgeTargetFiberBasepointHom_mem_rightAnodyneExtensions L.obj _) _
  CommSq.fac_right _

lemma edgeTargetFiberBasepointHom_comp_toOverL
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    edgeTargetFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x) ≫
        edgeTargetFiberToOverSliceRightRoofOverL ell x =
      edgeTargetFiberBasepointHom A.obj x ≫
        edgeTargetFiberToOverSliceRightRoof A (saturatedEdgeMarking ell) x ≫
        overSliceRightRoofToOverLReplacement ell x :=
  have : HasLiftingProperty
      (edgeTargetFiberBasepointHom L.obj (ell.hom.app (op ⦋0⦌) x))
      (overSliceRightRoofOverLReplacementProj ell x) :=
    rightAnodyneExtensions_hasLiftingProperty
      (edgeTargetFiberBasepointHom_mem_rightAnodyneExtensions L.obj _) _
  CommSq.fac_left _

/-- Helper: `edgeTargetFiberToOverSliceRightRoofOverL ell x ≫ overSliceRightRoofOverLToTargetRoof ell x`
agrees with `edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) (ell x)` on the
right-anodyne basepoint, hence is a bicategorical equivalence. -/
theorem edgeTargetFiberToOverSliceRightRoofOverL_comp_toTargetRoof_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    letI : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
    letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_rightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
    letI : SSet.Quasicategory (overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_rightFibration
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
      (ObjectProperty.homMk
        (edgeTargetFiberToOverSliceRightRoofOverL ell x ≫
          overSliceRightRoofOverLToTargetRoof ell x) :
        (⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x),
            inferInstance⟩) := by
  let _ : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
  let _ : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_rightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
  let _ : SSet.Quasicategory (overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
    quasicategory_of_rightFibration
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
  let xL := ell.hom.app (op ⦋0⦌) x
  let f : (⟨edgeTargetFiber L.obj xL, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨overSliceRightRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩ :=
    ObjectProperty.homMk
      (edgeTargetFiberToOverSliceRightRoofOverL ell x ≫ overSliceRightRoofOverLToTargetRoof ell x)
  let g : (⟨edgeTargetFiber L.obj xL, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨overSliceRightRoof L (equivEdgeMarking L.obj) xL, inferInstance⟩ :=
    ObjectProperty.homMk (edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL)
  refine (isBicategoricalEquivalence_iff_of_rightFibration_agree_on_rightAnodyne
    (p := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL)
    (j := edgeTargetFiberBasepointHom L.obj xL)
    (edgeTargetFiberBasepointHom_mem_rightAnodyneExtensions L.obj xL)
    (f := f) (g := g) ?_ ?_).2 ?_
  · change (edgeTargetFiberToOverSliceRightRoofOverL ell x ≫
        overSliceRightRoofOverLToTargetRoof ell x) ≫
        overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL =
      edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL ≫
        overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL
    rw [Category.assoc, overSliceRightRoofOverLToTargetRoof_comp_proj,
      edgeTargetFiberToOverSliceRightRoofOverL_comp_proj,
      edgeTargetFiberToOverSliceRightRoof_comp_leftEval]
  · change edgeTargetFiberBasepointHom L.obj xL ≫
        edgeTargetFiberToOverSliceRightRoofOverL ell x ≫
        overSliceRightRoofOverLToTargetRoof ell x =
      edgeTargetFiberBasepointHom L.obj xL ≫
        edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL
    rw [← Category.assoc, edgeTargetFiberBasepointHom_comp_toOverL, Category.assoc, Category.assoc,
      overSliceRightRoofToOverLReplacement_comp_toTargetRoof]
    apply pullback.hom_ext
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · have : Mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom := by
        change Mono (fullSubcomplexOnVertices _ _).ι; infer_instance
      apply (cancel_mono (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom).1
      apply MonoidalClosed.uncurry_injective
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨c, t⟩
      have hL1 :
          ((edgeTargetFiberBasepointHom A.obj x ≫
              edgeTargetFiberToOverSliceRightRoof A (saturatedEdgeMarking ell) x ≫
                overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                  (saturatedEdgeMarking_inverts ell) x ≫
                pullback.snd ell.hom
                  (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL)) ≫
            pullback.snd (endpointVertex L.obj xL)
              ((leftRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₁ L.obj)) ≫
            (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
          MonoidalClosed.curry (SSet.const x ≫ ell.hom) := by
        have h1 : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
            (saturatedEdgeMarking_inverts ell) x ≫
            pullback.snd ell.hom
              (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL) ≫
            pullback.snd (endpointVertex L.obj xL)
              ((leftRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₁ L.obj) ≫
            (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
            pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A (saturatedEdgeMarking ell)).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            (leftRoofQCatIncl A (saturatedEdgeMarking ell)).hom ≫
            (ihom PushoutCornerShape.{u}).map ell.hom := by
          dsimp only [overSliceRightRoofToLeftPullback, overSliceRightRoofMap]
          rw [← Category.assoc _ (pullback.snd ell.hom _), pullback.lift_snd,
            ← Category.assoc _ (pullback.snd (endpointVertex L.obj xL) _), pullback.lift_snd,
            Category.assoc]
          rfl
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h1]
        have h2 : edgeTargetFiberToOverSliceRightRoof A (saturatedEdgeMarking ell) x ≫
            pullback.snd (endpointVertex A.obj x)
              ((leftRoofToArrow A (saturatedEdgeMarking ell)).hom ≫ internalHomEdgeEval₁ A.obj) ≫
            (leftRoofQCatIncl A (saturatedEdgeMarking ell)).hom =
            edgeTargetFiberToHom A.obj x ≫
              (MonoidalClosed.pre pushoutCornerRightRetract.{u}).app A.obj := by
          dsimp only [edgeTargetFiberToOverSliceRightRoof]
          rw [← Category.assoc, pullback.lift_snd]; rfl
        have h2' :
            edgeTargetFiberToOverSliceRightRoof A (saturatedEdgeMarking ell) x ≫
              pullback.snd (endpointVertex A.obj x)
                ((leftRoofToArrow A (saturatedEdgeMarking ell)).hom ≫ internalHomEdgeEval₁ A.obj) ≫
              (leftRoofQCatIncl A (saturatedEdgeMarking ell)).hom ≫
              (ihom PushoutCornerShape.{u}).map ell.hom =
            (edgeTargetFiberToHom A.obj x ≫
              (MonoidalClosed.pre pushoutCornerRightRetract.{u}).app A.obj) ≫
              (ihom PushoutCornerShape.{u}).map ell.hom := by
          rw [← Category.assoc _ (leftRoofQCatIncl A (saturatedEdgeMarking ell)).hom,
            ← Category.assoc, h2]
        rw [h2', ← Category.assoc, ← Category.assoc, edgeTargetFiberBasepointHom_comp_toHom]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro _; rfl
      have hL2 :
          ((edgeTargetFiberBasepointHom L.obj xL ≫
              edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL) ≫
            pullback.snd (endpointVertex L.obj xL)
              ((leftRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₁ L.obj)) ≫
            (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
          MonoidalClosed.curry (SSet.const xL) := by
        have h2 : edgeTargetFiberToOverSliceRightRoof L (equivEdgeMarking L.obj) xL ≫
            pullback.snd (endpointVertex L.obj xL)
              ((leftRoofToArrow L (equivEdgeMarking L.obj)).hom ≫ internalHomEdgeEval₁ L.obj) ≫
            (leftRoofQCatIncl L (equivEdgeMarking L.obj)).hom =
            edgeTargetFiberToHom L.obj xL ≫
              (MonoidalClosed.pre pushoutCornerRightRetract.{u}).app L.obj := by
          dsimp only [edgeTargetFiberToOverSliceRightRoof]
          rw [← Category.assoc, pullback.lift_snd]; rfl
        rw [Category.assoc, Category.assoc, h2, ← Category.assoc,
          edgeTargetFiberBasepointHom_comp_toHom]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_curry]
        apply NatTrans.ext; funext V; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [hL1, hL2, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      change ell.hom.app U (A.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x) =
        L.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op (ell.hom.app (op ⦋0⦌) x)
      exact NatTrans.naturality_apply ell.hom (SimplexCategory.const U.unop ⦋0⦌ 0).op x
  · exact edgeTargetFiberToOverSliceRightRoof_equivMarking_isBicategoricalEquivalence L xL

/-- Helper: endpoint `0` of `overSliceRightRoofHomotopy A W x` is `rRoof ≫ iRoof`. -/
private lemma overSliceRightRoofHomotopy_zero
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
        (𝟙 (overSliceRightRoof A W x)) ≫
        overSliceRightRoofHomotopy A W x =
      overSliceRightRoofToEdgeTargetFiber A W x ≫ edgeTargetFiberToOverSliceRightRoof A W x := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [overSliceRightRoofHomotopy, edgeTargetFiberToOverSliceRightRoof,
      Category.assoc, pullback.lift_snd]
    have hlift :
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
            (𝟙 (overSliceRightRoof A W x)) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
            ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) =
        pullback.snd (endpointVertex A.obj x)
            ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
            (𝟙 (leftRoofQCat A W).obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
      · simp
    rw [← Category.assoc, hlift, Category.assoc, leftRoofHomotopy_at_zero]
    have hfac : overSliceRightRoofToEdgeTargetFiber A W x ≫ edgeTargetFiberToHom A.obj x =
      pullback.snd (endpointVertex A.obj x)
        ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
        (leftRoofToArrow A W).hom := pullback.lift_snd _ _ _
    rw [← Category.assoc, hfac, Category.assoc]
    rfl

/-- Helper: endpoint `1` of `overSliceRightRoofHomotopy A W x` is `𝟙`. -/
private lemma overSliceRightRoofHomotopy_one
    (A : SSet.QCat.{u}) (W : EdgeMarking A.obj) (x : A.obj _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
        (𝟙 (overSliceRightRoof A W x)) ≫
        overSliceRightRoofHomotopy A W x =
      𝟙 (overSliceRightRoof A W x) := by
  apply pullback.hom_ext
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [overSliceRightRoofHomotopy, Category.assoc, pullback.lift_snd, Category.id_comp]
    have hlift :
        CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
            (𝟙 (overSliceRightRoof A W x)) ≫
          ((Δ[1] : SSet.{u}) ◁ pullback.snd (endpointVertex A.obj x)
            ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)) =
        pullback.snd (endpointVertex A.obj x)
            ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj) ≫
          CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
            (𝟙 (leftRoofQCat A W).obj) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro y; rfl
      · simp
    rw [← Category.assoc, hlift, Category.assoc, leftRoofHomotopy_at_one, Category.comp_id]

/-- Helper: the curried homotopy edge `eH := curryHomotopyEdge (HU ≫ pU ≫ ell.hom)` is an
equivalence edge in `(ihom U_R).obj L.obj`. -/
private lemma overSliceRightRoof_eH_isEquivalence
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    EdgeIsEquivalence
      (SSet.Edge.mk' (SSet.yonedaEquiv
        (curryHomotopyEdge
          (overSliceRightRoofHomotopy A (saturatedEdgeMarking ell) x ≫
            overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x ≫ ell.hom)))) := by
  let W := saturatedEdgeMarking ell
  let UR := overSliceRightRoof A W x
  let pU : UR ⟶ A.obj := overSliceRightRoofLeftEval A W x
  let rRoof : UR ⟶ edgeTargetFiber A.obj x := overSliceRightRoofToEdgeTargetFiber A W x
  let HU : (Δ[1] : SSet.{u}) ⊗ UR ⟶ UR := overSliceRightRoofHomotopy A W x
  have : SSet.InnerFibration pU :=
    (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x).innerFibration
  have : SSet.Quasicategory UR := SSet.quasicategory_of_innerFibration pU
  let URQ : SSet.QCat.{u} := ⟨UR, inferInstance⟩
  let f0Q : URQ ⟶ L := ObjectProperty.homMk (rRoof ≫ edgeTargetFiberSource A.obj x ≫ ell.hom)
  let f1Q : URQ ⟶ L := ObjectProperty.homMk (pU ≫ ell.hom)
  have hrRoof_proj : rRoof ≫ edgeTargetFiberToOverSliceRightRoof A W x ≫ pU ≫ ell.hom =
      rRoof ≫ edgeTargetFiberSource A.obj x ≫ ell.hom := by
    rw [← Category.assoc (edgeTargetFiberToOverSliceRightRoof A W x),
      edgeTargetFiberToOverSliceRightRoof_comp_leftEval]
  refine curryHomotopyEdge_isEquivalence_of_pointwise (K := URQ) (Q := L)
    (HU ≫ pU ≫ ell.hom) f0Q f1Q
    (by rw [← Category.assoc, overSliceRightRoofHomotopy_zero, Category.assoc, hrRoof_proj]; rfl)
    (by rw [← Category.assoc, overSliceRightRoofHomotopy_one, Category.id_comp]; rfl)
    fun y ↦ ?_
  have hW_track : W.marked (pU.app (op ⦋1⦌)
      (HU.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UR.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y))) := by
    let pSnd := pullback.snd (endpointVertex A.obj x)
      ((leftRoofToArrow A W).hom ≫ internalHomEdgeEval₁ A.obj)
    have hHU_snd : HU ≫ pSnd = ((Δ[1] : SSet.{u}) ◁ pSnd) ≫ leftRoofHomotopy A W :=
      pullback.lift_snd _ _ _
    have hnat : pSnd.app (op ⦋1⦌) (UR.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y) =
        (leftRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (pSnd.app (op ⦋0⦌) y) :=
      NatTrans.naturality_apply pSnd (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y
    have hR : (leftRoofEdgeMarking A W).marked
        ((leftRoofHomotopy A W).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (leftRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              (pSnd.app (op ⦋0⦌) y))) :=
      leftRoofHomotopy_marked A W (pSnd.app (op ⦋0⦌) y)
    have hpU_eq : pU = pSnd ≫ leftRoofEvalLeft A W := rfl
    let ptUR : ((Δ[1] : SSet.{u}) ⊗ UR) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UR.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)
    have hpt_eq : pSnd.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUR) =
        (leftRoofHomotopy A W).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            (leftRoofQCat A W).obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              (pSnd.app (op ⦋0⦌) y)) := by
      have hc := ConcreteCategory.congr_hom
        (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ UR ⟶ (leftRoofQCat A W).obj ↦ φ.app (op ⦋1⦌))
          hHU_snd) ptUR
      change pSnd.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUR) =
        (leftRoofHomotopy A W).app (op ⦋1⦌)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
            pSnd.app (op ⦋1⦌) (UR.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)) at hc
      rw [hnat] at hc
      exact hc
    have heval : leftRoofEvalLeft A W =
        (leftRoofQCatIncl A W).hom ≫
          internalHomEvaluationAtVertex PushoutCornerShape.{u} A.obj
            (pushoutCornerLeftInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1) := by
      unfold leftRoofEvalLeft
      refine congrArg ((leftRoofQCatIncl A W).hom ≫ ·) ?_
      apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro f
      change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
          (pushoutCornerLeftInclusion.{u}.app U (SSet.stdSimplex.const 1 1 U),
            SSet.stdSimplex.objEquiv.symm (𝟙 U.unop)) =
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm f)).app U
          (PushoutCornerShape.{u}.map (SimplexCategory.const U.unop ⦋0⦌ 0).op
            (pushoutCornerLeftInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1),
            SSet.stdSimplex.objEquiv.symm (𝟙 U.unop))
      have hnatP := (NatTrans.naturality_apply pushoutCornerLeftInclusion.{u}
        (SimplexCategory.const U.unop ⦋0⦌ 0).op stdSimplex1Vertex1).symm
      rw [hnatP]
      rfl
    have hmarked_left := hR (pushoutCornerLeftInclusion.{u}.app (op ⦋0⦌) stdSimplex1Vertex1)
    change W.marked (pU.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUR))
    rw [hpU_eq]
    change W.marked ((leftRoofEvalLeft A W).app (op ⦋1⦌) (pSnd.app (op ⦋1⦌) (HU.app (op ⦋1⦌) ptUR)))
    rw [hpt_eq, heval]
    exact hmarked_left
  have hell_eq : EdgeIsEquivalence ((SSet.Edge.mk' (pU.app (op ⦋1⦌)
      (HU.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UR.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))).map ell.hom) :=
    saturatedEdgeMarking_inverts ell _ hW_track
  exact edgeIsEquivalence_of_edge_eq_fc _
    ((SSet.Edge.mk' (pU.app (op ⦋1⦌)
      (HU.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        UR.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y)))).map ell.hom)
    rfl hell_eq

/-- Map-level relative lifting of the inner `2`-horn `Λ[2, 1]` along a `RightFibration`. -/
private lemma rightFibration_liftHorn₂₁
    {X Y : SSet.{u}} (p : X ⟶ Y) [RightFibration p]
    (f₀₁ f₁₂ : (Δ[1] : SSet.{u}) ⟶ X)
    (hcompat : SSet.stdSimplex.δ (0 : Fin 2) ≫ f₀₁ = SSet.stdSimplex.δ (1 : Fin 2) ≫ f₁₂)
    (b : (Δ[2] : SSet.{u}) ⟶ Y)
    (hb₀₁ : f₀₁ ≫ p = SSet.stdSimplex.δ (2 : Fin 3) ≫ b)
    (hb₁₂ : f₁₂ ≫ p = SSet.stdSimplex.δ (0 : Fin 3) ≫ b) :
    ∃ σ : (Δ[2] : SSet.{u}) ⟶ X,
      SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = f₀₁ ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = f₁₂ ∧ σ ≫ p = b := by
  let h : (Λ[2, 1] : SSet.{u}) ⟶ X :=
    SSet.horn₂₁.isPushout.desc f₀₁ f₁₂ hcompat
  have hsquare : h ≫ p = (SSet.horn 2 (1 : Fin 3)).ι ≫ b := by
    apply SSet.horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inl_desc, hb₀₁]; rfl
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, hb₁₂]; rfl
  let sq : CommSq h (SSet.horn 2 (1 : Fin 3)).ι p b := ⟨hsquare⟩
  have : HasLiftingProperty (SSet.horn 2 (1 : Fin 3)).ι p :=
    RightFibration.hasLiftingProperty p (by decide)
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · calc SSet.stdSimplex.δ (2 : Fin 3) ≫ sq.lift =
          SSet.horn₂₁.ι₀₁ ≫ (SSet.horn 2 (1 : Fin 3)).ι ≫ sq.lift := rfl
      _ = SSet.horn₂₁.ι₀₁ ≫ h := by rw [sq.fac_left]
      _ = f₀₁ := SSet.horn₂₁.isPushout.inl_desc _ _ _
  · calc SSet.stdSimplex.δ (0 : Fin 3) ≫ sq.lift =
          SSet.horn₂₁.ι₁₂ ≫ (SSet.horn 2 (1 : Fin 3)).ι ≫ sq.lift := rfl
      _ = SSet.horn₂₁.ι₁₂ ≫ h := by rw [sq.fac_left]
      _ = f₁₂ := SSet.horn₂₁.isPushout.inr_desc _ _ _

/-- Lifting an equivalence edge along a `RightFibration` with prescribed **source** vertex. -/
private lemma rightFibration_exists_equivalence_lift_source
    {X Y : SSet.{u}} (p : X ⟶ Y) [RightFibration p] [SSet.Quasicategory Y]
    (x : X _⦋0⦌) {y : Y _⦋0⦌} (e : SSet.Edge (p.app (op ⦋0⦌) x) y)
    (he : EdgeIsEquivalence e) :
    ∃ s : X _⦋1⦌, X.δ 1 s = x ∧ p.app (op ⦋1⦌) s = e.edge := by
  let dInv := Truncated.inverseTriangleDataOfEdgeIsEquivalence e he
  let invEdge : SSet.Edge y (p.app (op ⦋0⦌) x) := SSet.Edge.ofTruncated dInv.inverse
  let rightTri : SSet.Edge.CompStruct e invEdge (SSet.Edge.id (p.app (op ⦋0⦌) x)) :=
    SSet.Edge.CompStruct.ofTruncated dInv.rightTriangle
  obtain ⟨gSimp, hg_tgt, hg_proj⟩ := RightFibration.exists_edge_lift_target p x invEdge
  let id_x : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (SSet.Edge.id x).edge
  let gMap : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm gSimp
  let triMap : (Δ[2] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm rightTri.simplex
  have hcompat : SSet.stdSimplex.δ (0 : Fin 2) ≫ id_x = SSet.stdSimplex.δ (0 : Fin 2) ≫ gMap := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 0 id_x, ← yonedaEquiv_delta_comp_fc 0 gMap]
    simp only [id_x, gMap, Equiv.apply_symm_apply]
    exact ((SSet.Edge.id x).tgt_eq).trans hg_tgt.symm
  have hb₀₂ : id_x ≫ p = SSet.stdSimplex.δ (1 : Fin 3) ≫ triMap := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← yonedaEquiv_delta_comp_fc 1 triMap]
    simp only [id_x, triMap, Equiv.apply_symm_apply]
    change p.app (op ⦋1⦌) (X.map (SimplexCategory.σ (0 : Fin 1)).op x) =
      Y.δ 1 rightTri.simplex
    rw [NatTrans.naturality_apply]
    simp [rightTri]; rfl
  have hb₁₂ : gMap ≫ p = SSet.stdSimplex.δ (0 : Fin 3) ≫ triMap := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, ← yonedaEquiv_delta_comp_fc 0 triMap]
    simp only [gMap, triMap, Equiv.apply_symm_apply]
    rw [hg_proj]
    simp [rightTri, invEdge]
  obtain ⟨σ, hσ1, _, hσp⟩ := RightFibration.liftHorn₂₂ p id_x gMap hcompat triMap hb₀₂ hb₁₂
  refine ⟨SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ), ?_, ?_⟩
  · rw [yonedaEquiv_delta_comp_fc 1 (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ)]
    have hδ1δ2 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
    rw [← Category.assoc, hδ1δ2, Category.assoc, hσ1, ← yonedaEquiv_delta_comp_fc 1 id_x]
    simpa [id_x] using (SSet.Edge.id x).src_eq
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hσp, ← yonedaEquiv_delta_comp_fc 2 triMap]
    simp [triMap]

/-- Abstract horn-cancellation helper for a `RightFibration q : E ⟶ B` (dual of
`leftFibration_verticalEdge_from_two_lifts`):
given an equivalence edge `e : Δ[1] ⟶ B` with `v0 = d₁ e`, `v1 = d₀ e`,
- `Hvr : Δ[1] ⟶ E` vertical over `id v0` from `h0` to `g0`,
- `K0Φ : Δ[1] ⟶ E` over `e` from `g0` to `f0`,
- `K2 : Δ[1] ⟶ E` over `e` from `h0` to `f1`,
produces a vertical edge `V : Δ[1] ⟶ E` over `id v1` from `f0` to `f1`. -/
private lemma rightFibration_verticalEdge_from_two_lifts
    {E B : SSet.{u}} (q : E ⟶ B) [RightFibration q] [SSet.Quasicategory B]
    (e : (Δ[1] : SSet.{u}) ⟶ B)
    (v0 v1 : B _⦋0⦌)
    (he0 : B.δ 1 (SSet.yonedaEquiv e) = v0) (he1 : B.δ 0 (SSet.yonedaEquiv e) = v1)
    (he_equiv : EdgeIsEquivalence (SSet.Edge.mk (SSet.yonedaEquiv e) he0 he1))
    (h0 g0 f0 f1 : (Δ[0] : SSet.{u}) ⟶ E)
    (Hvr K0Φ K2 : (Δ[1] : SSet.{u}) ⟶ E)
    (hH_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ Hvr = h0)
    (hH_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ Hvr = g0)
    (hH_proj : Hvr ≫ q = SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ e)
    (hK0_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K0Φ = g0)
    (hK0_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K0Φ = f0)
    (hK0_proj : K0Φ ≫ q = e)
    (hK2_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K2 = h0)
    (hK2_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K2 = f1)
    (hK2_proj : K2 ≫ q = e)
    (hf0_proj : q.app (op ⦋0⦌) (SSet.yonedaEquiv f0) = v1) :
    ∃ V : (Δ[1] : SSet.{u}) ⟶ E,
      SSet.stdSimplex.δ (1 : Fin 2) ≫ V = f0 ∧
      SSet.stdSimplex.δ (0 : Fin 2) ≫ V = f1 ∧
      V ≫ q = SSet.yonedaEquiv.symm (SSet.Edge.id v1).edge := by
  let s0e : (Δ[2] : SSet.{u}) ⟶ B := SSet.stdSimplex.σ (0 : Fin 2) ≫ e
  have hδ0σ0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ1σ0 : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hδ1δ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ0δ1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) =
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ0δ2 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  have hδ1δ2 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i; rfl
  -- Step 1: Compose Hvr (h0 ⟶ g0) and K0Φ (g0 ⟶ f0) via Λ[2, 1] over s0e to get K1 (h0 ⟶ f0) over e.
  obtain ⟨σ1, hσ1_2, hσ1_0, hσ1_proj⟩ :=
    rightFibration_liftHorn₂₁ q Hvr K0Φ (hH_tgt.trans hK0_src.symm) s0e
      hH_proj
      (by rw [hK0_proj]; dsimp only [s0e]; rw [← Category.assoc, hδ0σ0, Category.id_comp])
  let K1 : (Δ[1] : SSet.{u}) ⟶ E := SSet.stdSimplex.δ (1 : Fin 3) ≫ σ1
  have hK1_proj : K1 ≫ q = e := by
    dsimp only [K1]; rw [Category.assoc, hσ1_proj]; dsimp only [s0e]
    rw [← Category.assoc, hδ1σ0, Category.id_comp]
  have hK1_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K1 = h0 := by
    dsimp only [K1]; rw [← Category.assoc, hδ1δ1, Category.assoc, hσ1_2, hH_src]
  have hK1_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K1 = f0 := by
    dsimp only [K1]; rw [← Category.assoc, hδ0δ1, Category.assoc, hσ1_0, hK0_tgt]
  -- Step 2: Left-inverse triangle `e ∘ e⁻¹ = id v1`: d₂ = e⁻¹, d₀ = e, d₁ = id v1.
  let eEdge : SSet.Edge v0 v1 := SSet.Edge.mk (SSet.yonedaEquiv e) he0 he1
  let dInv := Truncated.inverseTriangleDataOfEdgeIsEquivalence eEdge he_equiv
  let leftTri : SSet.Edge.CompStruct (SSet.Edge.ofTruncated dInv.inverse) eEdge (SSet.Edge.id v1) :=
    SSet.Edge.CompStruct.ofTruncated dInv.leftTriangle
  let triMap : (Δ[2] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm leftTri.simplex
  have htri_0 : SSet.stdSimplex.δ (0 : Fin 3) ≫ triMap = e := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 0 triMap]
    simp [triMap, eEdge]
  have htri_1 : SSet.stdSimplex.δ (1 : Fin 3) ≫ triMap =
      SSet.yonedaEquiv.symm (SSet.Edge.id v1).edge := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 1 triMap]
    simp [triMap]
  let id_f0 : (Δ[1] : SSet.{u}) ⟶ E :=
    SSet.yonedaEquiv.symm (SSet.Edge.id (SSet.yonedaEquiv f0)).edge
  have hid_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ id_f0 = f0 := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 1 id_f0]
    simpa [id_f0] using (SSet.Edge.id (SSet.yonedaEquiv f0)).src_eq
  have hid_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ id_f0 = f0 := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 0 id_f0]
    simpa [id_f0] using (SSet.Edge.id (SSet.yonedaEquiv f0)).tgt_eq
  have hid_proj : id_f0 ≫ q = SSet.stdSimplex.δ (1 : Fin 3) ≫ triMap := by
    rw [htri_1]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    simp only [id_f0, Equiv.apply_symm_apply]
    change q.app (op ⦋1⦌) (E.map (SimplexCategory.σ (0 : Fin 1)).op (SSet.yonedaEquiv f0)) =
      B.map (SimplexCategory.σ (0 : Fin 1)).op v1
    rw [NatTrans.naturality_apply, hf0_proj]
  -- Lift Λ[2, 2] with d₁ = id_f0 (f0 ⟶ f0), d₀ = K1 (h0 ⟶ f0) over triMap to get K1_inv : f0 ⟶ h0.
  obtain ⟨σ2, hσ2_1, hσ2_0, hσ2_proj⟩ :=
    RightFibration.liftHorn₂₂ q id_f0 K1 (hid_tgt.trans hK1_tgt.symm) triMap
      hid_proj (hK1_proj.trans htri_0.symm)
  let K1_inv : (Δ[1] : SSet.{u}) ⟶ E := SSet.stdSimplex.δ (2 : Fin 3) ≫ σ2
  have hK1inv_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K1_inv = f0 := by
    dsimp only [K1_inv]; rw [← Category.assoc, hδ1δ2, Category.assoc, hσ2_1, hid_src]
  have hK1inv_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K1_inv = h0 := by
    dsimp only [K1_inv]; rw [← Category.assoc, hδ0δ2, Category.assoc, hσ2_0, hK1_src]
  have hK1inv_proj : K1_inv ≫ q = SSet.stdSimplex.δ (2 : Fin 3) ≫ triMap := by
    dsimp only [K1_inv]; rw [Category.assoc, hσ2_proj]
  -- Step 3: Compose K1_inv (f0 ⟶ h0) and K2 (h0 ⟶ f1) via Λ[2, 1] over triMap to get V : f0 ⟶ f1!
  obtain ⟨σ3, hσ3_2, hσ3_0, hσ3_proj⟩ :=
    rightFibration_liftHorn₂₁ q K1_inv K2 (hK1inv_tgt.trans hK2_src.symm) triMap
      hK1inv_proj (hK2_proj.trans htri_0.symm)
  refine ⟨SSet.stdSimplex.δ (1 : Fin 3) ≫ σ3, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hδ1δ1, Category.assoc, hσ3_2, hK1inv_src]
  · rw [← Category.assoc, hδ0δ1, Category.assoc, hσ3_0, hK2_tgt]
  · rw [Category.assoc, hσ3_proj, htri_1]

/-- Abstract left-quasi-inverse construction for a map `ΦR : Lx ⟶ ER` between right fibrations
over a quasicategory `L` (exact dual of `leftFibration_exists_left_quasiInverse_homotopy`). -/
private lemma rightFibration_exists_left_quasiInverse_homotopy
    {L : SSet.QCat.{u}} {UR ER Lx : SSet.{u}}
    {pR : ER ⟶ L.obj} [RightFibration pR]
    {q0 : Lx ⟶ L.obj} [RightFibration q0]
    (iR : UR ⟶ ER) (hiR : UnderSliceFibrantReplacement.rightAnodyneExtensions iR)
    (ΦR : Lx ⟶ ER) (hΦR : ΦR ≫ pR = q0)
    (HU : (Δ[1] : SSet.{u}) ⊗ UR ⟶ UR) (g0 : UR ⟶ UR)
    (hHU0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 UR) ≫ HU = g0)
    (hHU1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 UR) ≫ HU = 𝟙 UR)
    (targetMap : UR ⟶ Lx) (htarget_proj : targetMap ≫ q0 = g0 ≫ iR ≫ pR)
    (heH_equiv_raw : EdgeIsEquivalence
      (SSet.Edge.mk' (SSet.yonedaEquiv (curryHomotopyEdge (HU ≫ iR ≫ pR)))))
    (Hvert_r_hom : (Δ[1] : SSet.{u}) ⊗ UR ⟶ ER)
    (hHvr0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 UR) ≫ Hvert_r_hom =
      g0 ≫ iR)
    (hHvr1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 UR) ≫ Hvert_r_hom =
      targetMap ≫ ΦR)
    (hHvr_proj : Hvert_r_hom ≫ pR =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) UR ≫ g0 ≫ iR ≫ pR) :
    ∃ (τ : ER ⟶ Lx) (HExt : (Δ[1] : SSet.{u}) ⊗ ER ⟶ ER),
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 ER) ≫ HExt = τ ≫ ΦR ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 ER) ≫ HExt = 𝟙 ER ∧
      HExt ≫ pR = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) ER ≫ (τ ≫ ΦR) ≫ pR := by
  let eHMap : (Δ[1] : SSet.{u}) ⟶ (ihom UR).obj L.obj := curryHomotopyEdge (HU ≫ iR ≫ pR)
  let v0L : ((ihom UR).obj L.obj) _⦋0⦌ := SSet.yonedaEquiv (curryVertex (g0 ≫ iR ≫ pR))
  let v1L : ((ihom UR).obj L.obj) _⦋0⦌ := SSet.yonedaEquiv (curryVertex (iR ≫ pR))
  have heH_src : ((ihom UR).obj L.obj).δ 1 (SSet.yonedaEquiv eHMap) = v0L := by
    rw [yonedaEquiv_delta_comp_fc 1 eHMap,
      curryHomotopyEdge_zero (HU ≫ iR ≫ pR) (g0 ≫ iR ≫ pR) (by rw [← Category.assoc, hHU0])]
  have heH_tgt : ((ihom UR).obj L.obj).δ 0 (SSet.yonedaEquiv eHMap) = v1L := by
    rw [yonedaEquiv_delta_comp_fc 0 eHMap,
      curryHomotopyEdge_one (HU ≫ iR ≫ pR) (iR ≫ pR)
        (by rw [← Category.assoc, hHU1, Category.id_comp])]
  let eH : SSet.Edge v0L v1L := SSet.Edge.mk (SSet.yonedaEquiv eHMap) heH_src heH_tgt
  have heH_equiv : EdgeIsEquivalence eH :=
    edgeIsEquivalence_of_edge_eq_fc eH (SSet.Edge.mk' (SSet.yonedaEquiv eHMap)) rfl heH_equiv_raw
  let targetVert : ((ihom UR).obj Lx) _⦋0⦌ := SSet.yonedaEquiv (curryVertex targetMap)
  have htarget_v : ((ihom UR).map q0).app (op ⦋0⦌) targetVert = v0L := by
    dsimp only [targetVert, v0L]
    rw [← SSet.yonedaEquiv_comp, curryVertex_comp_ihomMap, htarget_proj]
  have : SSet.Quasicategory ((ihom UR).obj L.obj) := inferInstance
  obtain ⟨k0Simp, hk0_src, hk0_proj⟩ :=
    rightFibration_exists_equivalence_lift_source ((ihom UR).map q0) targetVert
      (eH.castEndpoints htarget_v rfl)
      (edgeIsEquivalence_of_edge_eq_fc _ eH (castEndpoints_edge_fc htarget_v rfl eH) heH_equiv)
  let K0 : (Δ[1] : SSet.{u}) ⟶ (ihom UR).obj Lx := SSet.yonedaEquiv.symm k0Simp
  let σ : UR ⟶ Lx :=
    CartesianMonoidalCategory.lift (𝟙 UR) (toDeltaZero UR) ≫
      MonoidalClosed.uncurry (SSet.stdSimplex.δ (0 : Fin 2) ≫ K0)
  have hK0_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ K0 = curryVertex σ := by
    apply MonoidalClosed.uncurry_injective
    rw [curryVertex, MonoidalClosed.uncurry_curry]
    dsimp only [σ]; rw [← Category.assoc]
    have hfst : CartesianMonoidalCategory.fst UR (Δ[0] : SSet.{u}) ≫
        CartesianMonoidalCategory.lift (𝟙 UR) (toDeltaZero UR) = 𝟙 (UR ⊗ (Δ[0] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    rw [hfst, Category.id_comp]
  have hK0_src : SSet.stdSimplex.δ (1 : Fin 2) ≫ K0 = curryVertex targetMap := by
    apply SSet.yonedaEquiv.injective
    rw [← yonedaEquiv_delta_comp_fc 1 K0, Equiv.apply_symm_apply]
    exact hk0_src
  have hK0_proj : K0 ≫ (ihom UR).map q0 = eHMap := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hk0_proj.trans (castEndpoints_edge_fc htarget_v rfl eH)
  have hσ_proj : σ ≫ q0 = iR ≫ pR := by
    have h1 := congrArg (SSet.stdSimplex.δ (0 : Fin 2) ≫ ·) hK0_proj
    rw [← Category.assoc, hK0_tgt, curryVertex_comp_ihomMap] at h1
    have h2 : SSet.stdSimplex.δ (0 : Fin 2) ≫ eHMap = curryVertex (iR ≫ pR) :=
      curryHomotopyEdge_one (HU ≫ iR ≫ pR) (iR ≫ pR)
        (by rw [← Category.assoc, hHU1, Category.id_comp])
    rw [h2] at h1
    exact curryVertex_injective h1
  have : HasLiftingProperty iR q0 := rightAnodyneExtensions_hasLiftingProperty hiR q0
  let sqτ : CommSq σ iR q0 pR := ⟨hσ_proj⟩
  let τ : ER ⟶ Lx := sqτ.lift
  have hiR_τ : iR ≫ τ = σ := sqτ.fac_left
  have hτ_proj : τ ≫ q0 = pR := sqτ.fac_right
  let Hvert_r : (Δ[1] : SSet.{u}) ⟶ (ihom UR).obj ER := curryHomotopyEdge Hvert_r_hom
  have hHvert_r0 : SSet.stdSimplex.δ (1 : Fin 2) ≫ Hvert_r = curryVertex (g0 ≫ iR) :=
    curryHomotopyEdge_zero _ _ hHvr0
  have hHvert_r1 : SSet.stdSimplex.δ (0 : Fin 2) ≫ Hvert_r = curryVertex (targetMap ≫ ΦR) :=
    curryHomotopyEdge_one _ _ hHvr1
  have hHvert_r_proj : Hvert_r ≫ (ihom UR).map pR =
      SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ eHMap := by
    rw [curryHomotopyEdge_comp_ihomMap, hHvr_proj]
    have hbase : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (0 : Fin 2) ≫ eHMap =
        toDeltaZero (Δ[1] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2) ≫ eHMap := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
    rw [hbase]
    have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ eHMap = curryVertex (g0 ≫ iR ≫ pR) :=
      curryHomotopyEdge_zero (HU ≫ iR ≫ pR) _ (by rw [← Category.assoc, hHU0])
    rw [h1]
    apply MonoidalClosed.uncurry_injective
    rw [curryHomotopyEdge, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      curryVertex, MonoidalClosed.uncurry_curry]
    apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; rintro ⟨u, t⟩
    rfl
  let K2 : (Δ[1] : SSet.{u}) ⟶ (ihom UR).obj ER := curryHomotopyEdge (HU ≫ iR)
  obtain ⟨V, hV_src, hV_tgt0, hV_proj⟩ :=
    rightFibration_verticalEdge_from_two_lifts ((ihom UR).map pR) eHMap v0L v1L
      heH_src heH_tgt heH_equiv
      (curryVertex (g0 ≫ iR)) (curryVertex (targetMap ≫ ΦR))
      (curryVertex (iR ≫ τ ≫ ΦR)) (curryVertex iR)
      Hvert_r (K0 ≫ (ihom UR).map ΦR) K2
      hHvert_r0 hHvert_r1 hHvert_r_proj
      (by rw [← Category.assoc, hK0_src, curryVertex_comp_ihomMap])
      (by rw [← Category.assoc, hK0_tgt, curryVertex_comp_ihomMap, ← Category.assoc iR, hiR_τ])
      (by rw [Category.assoc, ← Functor.map_comp, hΦR, hK0_proj])
      (curryHomotopyEdge_zero (HU ≫ iR) (g0 ≫ iR) (by rw [← Category.assoc, hHU0]))
      (curryHomotopyEdge_one (HU ≫ iR) iR (by rw [← Category.assoc, hHU1, Category.id_comp]))
      (by rw [curryHomotopyEdge_comp_ihomMap, Category.assoc])
      (by dsimp only [v1L]; rw [← SSet.yonedaEquiv_comp, curryVertex_comp_ihomMap,
        Category.assoc, Category.assoc, hΦR, ← Category.assoc iR, hiR_τ, hσ_proj])
  have hV_tgt : SSet.stdSimplex.δ (0 : Fin 2) ≫ V = curryVertex (iR ≫ 𝟙 ER) := by
    rw [Category.comp_id]; exact hV_tgt0
  let HV : (Δ[1] : SSet.{u}) ⊗ UR ⟶ ER := uncurryHomotopyEdge V
  have hHV_proj : HV ≫ pR =
      CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) UR ≫ iR ≫ (τ ≫ ΦR) ≫ pR := by
    rw [uncurryHomotopyEdge_comp, hV_proj, uncurryHomotopyEdge_const,
      Category.assoc, hΦR, hτ_proj]
  obtain ⟨HExt, _, hHExt0, hHExt1, hHExt_proj⟩ :=
    rightFibration_verticalHomotopy_extend_of_rightAnodyne (p := pR) hiR
      (f := τ ≫ ΦR) (g := 𝟙 ER)
      (by rw [Category.assoc, hΦR, hτ_proj, Category.id_comp])
      HV
      (uncurryHomotopyEdge_zero V (iR ≫ τ ≫ ΦR) hV_src)
      (uncurryHomotopyEdge_one V (iR ≫ 𝟙 ER) hV_tgt)
      hHV_proj
  exact ⟨τ, HExt, hHExt0, hHExt1, hHExt_proj⟩

/-- **Unconditional Over-`L` Equivalence Theorem (Group 2)**:
for EVERY morphism of quasicategories `ell : A ⟶ L` and EVERY vertex `x : A.obj _⦋0⦌`, BOTH
`edgeTargetFiberToOverSliceRightRoofOverL ell x : L_{/ ell x} ⟶ E_R` and
`overSliceRightRoofOverLToTargetRoof ell x : E_R ⟶ U_R` are bicategorical equivalences! -/
theorem overSliceRightRoofOverL_equivalences
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x : A.obj _⦋0⦌) :
    letI : RightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      edgeTargetFiberSource_rightFibration L.obj (ell.hom.app (op ⦋0⦌) x)
    letI : SSet.Quasicategory (edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_rightFibration (edgeTargetFiberSource L.obj (ell.hom.app (op ⦋0⦌) x))
    letI : SSet.Quasicategory (overSliceRightRoofOverLReplacement ell x) :=
      quasicategory_of_rightFibration (overSliceRightRoofOverLReplacementProj ell x)
    letI : SSet.Quasicategory (overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x)) :=
      quasicategory_of_rightFibration
        (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    IsBicategoricalEquivalence
        (ObjectProperty.homMk (edgeTargetFiberToOverSliceRightRoofOverL ell x) :
          (⟨edgeTargetFiber L.obj (ell.hom.app (op ⦋0⦌) x), inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overSliceRightRoofOverLReplacement ell x, inferInstance⟩) ∧
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overSliceRightRoofOverLToTargetRoof ell x) :
          (⟨overSliceRightRoofOverLReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨overSliceRightRoof L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x),
              inferInstance⟩) := by
  let xL := ell.hom.app (op ⦋0⦌) x
  let ER := overSliceRightRoofOverLReplacement ell x
  let pR : ER ⟶ L.obj := overSliceRightRoofOverLReplacementProj ell x
  let Lx := edgeTargetFiber L.obj xL
  let UR := overSliceRightRoof L (equivEdgeMarking L.obj) xL
  have : RightFibration (edgeTargetFiberSource L.obj xL) := edgeTargetFiberSource_rightFibration L.obj xL
  have : SSet.Quasicategory Lx := quasicategory_of_rightFibration (edgeTargetFiberSource L.obj xL)
  have : SSet.Quasicategory ER := quasicategory_of_rightFibration pR
  have : SSet.Quasicategory UR :=
    quasicategory_of_rightFibration (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL)
  let LxQ : SSet.QCat.{u} := ⟨Lx, inferInstance⟩
  let ERQ : SSet.QCat.{u} := ⟨ER, inferInstance⟩
  let URQ : SSet.QCat.{u} := ⟨UR, inferInstance⟩
  let ΦRQ : LxQ ⟶ ERQ := ObjectProperty.homMk (edgeTargetFiberToOverSliceRightRoofOverL ell x)
  let ΨRQ : ERQ ⟶ URQ := ObjectProperty.homMk (overSliceRightRoofOverLToTargetRoof ell x)
  let W := saturatedEdgeMarking ell
  let URA := overSliceRightRoof A W x
  let pU : URA ⟶ A.obj := overSliceRightRoofLeftEval A W x
  let iR : URA ⟶ ER := overSliceRightRoofToOverLReplacement ell x
  let rRoof : URA ⟶ edgeTargetFiber A.obj x := overSliceRightRoofToEdgeTargetFiber A W x
  let iRoof : edgeTargetFiber A.obj x ⟶ URA := edgeTargetFiberToOverSliceRightRoof A W x
  let ΦR : Lx ⟶ ER := edgeTargetFiberToOverSliceRightRoofOverL ell x
  have hiRpR : iR ≫ pR = pU ≫ ell.hom := toRightFibrantReplacement_comp_proj _
  obtain ⟨Hvert, hHvert0, hHvert1, hHvert_proj⟩ :=
    rightFibration_verticalHomotopy_of_agree_on_rightAnodyne (p := pR)
      (edgeTargetFiberBasepointHom_mem_rightAnodyneExtensions A.obj x)
      (f := iRoof ≫ iR)
      (g := UnderSliceLeftRoofFactorization.edgeTargetFiberMap ell.hom x ≫ ΦR)
      (by
        rw [Category.assoc, hiRpR, ← Category.assoc,
          edgeTargetFiberToOverSliceRightRoof_comp_leftEval,
          Category.assoc, edgeTargetFiberToOverSliceRightRoofOverL_comp_proj,
          edgeTargetFiberMap_comp_source_fc])
      (by
        rw [← Category.assoc (edgeTargetFiberBasepointHom A.obj x)
            (UnderSliceLeftRoofFactorization.edgeTargetFiberMap ell.hom x),
          edgeTargetFiberBasepointHom_comp_map_fc]
        exact (edgeTargetFiberBasepointHom_comp_toOverL ell x).symm)
  obtain ⟨τ, HExt, hHExt0, hHExt1, hHExt_proj⟩ :=
    rightFibration_exists_left_quasiInverse_homotopy (L := L)
      (pR := pR) (q0 := edgeTargetFiberSource L.obj xL)
      iR (toRightFibrantReplacement_rightAnodyne (pU ≫ ell.hom))
      ΦR (edgeTargetFiberToOverSliceRightRoofOverL_comp_proj ell x)
      (overSliceRightRoofHomotopy A W x) (rRoof ≫ iRoof)
      (overSliceRightRoofHomotopy_zero A W x)
      (overSliceRightRoofHomotopy_one A W x)
      (rRoof ≫ UnderSliceLeftRoofFactorization.edgeTargetFiberMap ell.hom x)
      (by
        rw [Category.assoc, edgeTargetFiberMap_comp_source_fc, Category.assoc, hiRpR,
          ← Category.assoc iRoof, edgeTargetFiberToOverSliceRightRoof_comp_leftEval])
      (by rw [hiRpR]; exact overSliceRightRoof_eH_isEquivalence ell x)
      (((Δ[1] : SSet.{u}) ◁ rRoof) ≫ Hvert)
      (by
        have hlift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 URA) ≫
            ((Δ[1] : SSet.{u}) ◁ rRoof) =
            rRoof ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0)
              (𝟙 (edgeTargetFiber A.obj x)) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
          · simp
        rw [← Category.assoc, hlift, Category.assoc, hHvert0, Category.assoc])
      (by
        have hlift : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 URA) ≫
            ((Δ[1] : SSet.{u}) ◁ rRoof) =
            rRoof ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1)
              (𝟙 (edgeTargetFiber A.obj x)) := by
          apply CartesianMonoidalCategory.hom_ext
          · apply NatTrans.ext; funext U; apply ConcreteCategory.hom_ext; intro _; rfl
          · simp
        rw [← Category.assoc, hlift, Category.assoc, hHvert1, ← Category.assoc])
      (by
        rw [Category.assoc, hHvert_proj, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          Category.assoc, Category.assoc])
  let τQ : ERQ ⟶ LxQ := ObjectProperty.homMk τ
  let _ : Category (ERQ ⟶ ERQ) := SSet.QCat.bicategory.homCategory ERQ ERQ
  let hτΦ : τQ ≫ ΦRQ ≅ 𝟙 ERQ :=
    twoIso_of_verticalHomotopy_rightFibration (p := pR) (f := τQ ≫ ΦRQ) (g := 𝟙 ERQ)
      HExt hHExt0 hHExt1 hHExt_proj
  have hComp : IsBicategoricalEquivalence (ΦRQ ≫ ΨRQ) :=
    edgeTargetFiberToOverSliceRightRoofOverL_comp_toTargetRoof_isBicategoricalEquivalence ell x
  obtain ⟨hΦ, hΨ, _⟩ :=
    isBicategoricalEquivalence_of_left_quasiInverse_and_comp ΦRQ ΨRQ τQ hτΦ hComp
  exact ⟨hΦ, hΨ⟩

end Group2OverLEquivalence

/-! ## Section 3: Over-`A` Descent Reduction for `hfib` (Discharging `hPull`, `ψ`, `hψ`, `hcomm`) -/

section OverADescentReductionForHFib

/-- **Group 1 (`underSliceLeftRoof`) `hfib` reduction from over-`A` fiber groupoidification and
over-`A` descent `d_A`**: discharges `ψ`, `hψ`, and `hcomm` unconditionally using
`underSliceLeftRoofOverL_equivalences` (Section 2a) and `DirectRoofDescent` fiberwise pullback
stability of `LeftFibration` equivalences. -/
theorem underSliceLeftRoof_hfib_of_overA_groupoidification_and_overADescent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hFibGroupoid :
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
      have : LeftFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofOverAReplacementProj ell x)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (underSliceLeftRoofOverAReplacementProj ell x)) :=
        quasicategory_of_leftFibration
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofOverAReplacementProj ell x))
      MappingQuasicategoryLocalizationProperty
        (allEdgesMarking (pullback (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (endpointVertex A.obj b)
              (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
            (pullback.snd (endpointVertex A.obj b)
              (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
              underSliceLeftRoofToOverAReplacement ell x)
            (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj,
              pullback.condition])) :
          (⟨pullback (endpointVertex A.obj b)
              (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A.obj b)
              (underSliceLeftRoofOverAReplacementProj ell x), inferInstance⟩))
    (hdA :
      have : SSet.Quasicategory (underSliceLeftRoofOverAReplacement ell x) :=
        quasicategory_of_leftFibration (underSliceLeftRoofOverAReplacementProj ell x)
      have : LeftFibration
          (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback ell.hom (underSliceLeftRoofOverLReplacementProj ell x)) :=
        quasicategory_of_leftFibration
          (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceLeftRoofOverAToOverLPullback ell x) :
          (⟨underSliceLeftRoofOverAReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback ell.hom (underSliceLeftRoofOverLReplacementProj ell x), inferInstance⟩)) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine MarkedCartesianLifts.underSliceLeftRoof_hfib_of_allEdges_localization ell x b ?_
  let xL := ell.hom.app (op ⦋0⦌) x
  let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
  let pA := underSliceLeftRoofOverAReplacementProj ell x
  let pL := underSliceLeftRoofOverLReplacementProj ell x
  let pUL := underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) xL
  let pPbL := pullback.fst ell.hom pL
  let p₂ := pullback.fst ell.hom pUL
  have : LeftFibration pPbL := leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom pL)
  have : LeftFibration p₂ := leftFibration_of_isPullback (IsPullback.of_hasPullback ell.hom pUL)
  have : LeftFibration (pullback.fst (endpointVertex A.obj b) pA) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration (pullback.fst (endpointVertex A.obj b) pPbL) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : LeftFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
    leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
    (qcatIsofibration_pullback_fst _ _
      (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) pA) :=
    quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) pA)
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) pPbL) :=
    quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) pPbL)
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
    quasicategory_of_leftFibration (pullback.fst (endpointVertex A.obj b) p₂)
  have hdA_proj : underSliceLeftRoofOverAToOverLPullback ell x ≫ pPbL = pA :=
    leftFibrantReplacementLift_comp_proj _ _ _ (pullback.lift_fst _ _ _)
  have hΨL_eq := (underSliceLeftRoofOverL_equivalences ell x).2
  have hPbΨL_eq :=
    DirectRoofDescent.isBicategoricalEquivalence_pullback_of_leftFibrations_over_base ell.hom
      pL pUL (underSliceLeftRoofOverLToTargetRoof ell x)
      (underSliceLeftRoofOverLToTargetRoof_comp_proj ell x) hΨL_eq
  have hFib_dA :=
    DirectRoofDescent.isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_leftFibration
      pA pPbL (underSliceLeftRoofOverAToOverLPullback ell x) hdA_proj hdA b
  have hFib_ΨL :=
    DirectRoofDescent.isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_leftFibration
      pPbL p₂
      (pullback.lift pPbL
        (pullback.snd ell.hom pL ≫ underSliceLeftRoofOverLToTargetRoof ell x)
        (by rw [Category.assoc, underSliceLeftRoofOverLToTargetRoof_comp_proj, pullback.condition]))
      (pullback.lift_fst _ _ _) hPbΨL_eq b
  let jb :
      (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b) pA, inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
        (pullback.snd (endpointVertex A.obj b) p₁ ≫ underSliceLeftRoofToOverAReplacement ell x)
        (by rw [Category.assoc, underSliceLeftRoofToOverAReplacement_comp_proj, pullback.condition]))
  let dAb :
      (⟨pullback (endpointVertex A.obj b) pA, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b) pPbL, inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst (endpointVertex A.obj b) pA)
        (pullback.snd (endpointVertex A.obj b) pA ≫ underSliceLeftRoofOverAToOverLPullback ell x)
        (by rw [Category.assoc, hdA_proj, pullback.condition]))
  let ΨPb_b :
      (⟨pullback (endpointVertex A.obj b) pPbL, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst (endpointVertex A.obj b) pPbL)
        (pullback.snd (endpointVertex A.obj b) pPbL ≫
          pullback.lift pPbL
            (pullback.snd ell.hom pL ≫ underSliceLeftRoofOverLToTargetRoof ell x)
            (by rw [Category.assoc, underSliceLeftRoofOverLToTargetRoof_comp_proj, pullback.condition]))
        (by rw [Category.assoc, pullback.lift_fst, pullback.condition]))
  have hcomp_total :
      underSliceLeftRoofToOverAReplacement ell x ≫
        underSliceLeftRoofOverAToOverLPullback ell x ≫
        pullback.lift pPbL
          (pullback.snd ell.hom pL ≫ underSliceLeftRoofOverLToTargetRoof ell x)
          (by rw [Category.assoc, underSliceLeftRoofOverLToTargetRoof_comp_proj, pullback.condition]) =
      underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x := by
    rw [← Category.assoc]
    have h1 : underSliceLeftRoofToOverAReplacement ell x ≫
        underSliceLeftRoofOverAToOverLPullback ell x =
        pullback.lift p₁ (underSliceLeftRoofToOverLReplacement ell x)
          (toLeftFibrantReplacement_comp_proj _).symm :=
      toLeftFibrantReplacement_comp_lift _ _ _ (pullback.lift_fst _ _ _)
    rw [h1]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change pullback.lift p₁ (underSliceLeftRoofToOverLReplacement ell x) _ ≫
          pullback.fst ell.hom pL = _
      rw [pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
      change (pullback.lift p₁ (underSliceLeftRoofToOverLReplacement ell x) _ ≫
          pullback.snd ell.hom pL) ≫ underSliceLeftRoofOverLToTargetRoof ell x = _
      rw [pullback.lift_snd, underSliceLeftRoofToOverLReplacement_comp_toTargetRoof]
  have hfac :
      jb ≫ dAb ≫ ΨPb_b =
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change ((jb.hom ≫ dAb.hom) ≫ ΨPb_b.hom) ≫ pullback.fst _ _ = _
      simp [jb, dAb, ΨPb_b]
    · change ((jb.hom ≫ dAb.hom) ≫ ΨPb_b.hom) ≫ pullback.snd _ _ = _
      dsimp only [jb, dAb, ΨPb_b]
      simp only [Category.assoc]
      change pullback.lift _ _ _ ≫ pullback.lift _ _ _ ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ =
        pullback.lift _ _ _ ≫ pullback.snd _ _
      simp only [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]
      exact congrArg (pullback.snd (endpointVertex A.obj b) p₁ ≫ ·) hcomp_total
  have hLoc := mappingLocalization_comp_of_isBicategoricalEquivalence
    (allEdgesMarking (pullback (endpointVertex A.obj b) p₁)) jb (dAb ≫ ΨPb_b)
    hFibGroupoid (hFib_dA.comp hFib_ΨL)
  rw [hfac] at hLoc
  exact hLoc

/-- **Group 1 (`underSliceLeftRoof`) `hfib` reduction purely to `hSmooth` and over-`A` descent `d_A`**:
discharges `hPull` unconditionally via `DirectRoofDescent.overSliceEdgeSourceProjection_pullback_leftAnodyne_isWLocalizationEquivalence`
and discharges `ψ`, `hψ`, and `hcomm` unconditionally via `underSliceLeftRoofOverL_equivalences`. -/
theorem underSliceLeftRoof_hfib_of_smooth_and_overADescent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hSmooth :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (overSliceEdgeSourceProjection A.obj b)
          (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x) ≫
            overSliceBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b)
            (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x))
          (by rw [Category.assoc, overSliceBasepointHom_comp_proj, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hdA :
      have : SSet.Quasicategory (underSliceLeftRoofOverAReplacement ell x) :=
        quasicategory_of_leftFibration (underSliceLeftRoofOverAReplacementProj ell x)
      have : LeftFibration
          (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x)) :=
        leftFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback ell.hom (underSliceLeftRoofOverLReplacementProj ell x)) :=
        quasicategory_of_leftFibration
          (pullback.fst ell.hom (underSliceLeftRoofOverLReplacementProj ell x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (underSliceLeftRoofOverAToOverLPullback ell x) :
          (⟨underSliceLeftRoofOverAReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback ell.hom (underSliceLeftRoofOverLReplacementProj ell x), inferInstance⟩)) :
    let p₁ := underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (underSliceLeftRoofRightEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (underSliceLeftRoofRightEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (underSliceLeftRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : underSliceLeftRoofToRightPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) :=
  underSliceLeftRoof_hfib_of_overA_groupoidification_and_overADescent ell x b
    (leftAnodyne_fiber_allEdges_localization_of_overSlice_smooth_and_pullback
      (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
      (underSliceLeftRoofRightEval_qcatIsofibration_saturated ell x)
      (underSliceLeftRoofOverAReplacementProj ell x)
      (underSliceLeftRoofToOverAReplacement ell x)
      (underSliceLeftRoofToOverAReplacement_comp_proj ell x)
      b hSmooth
      (DirectRoofDescent.overSliceEdgeSourceProjection_pullback_leftAnodyne_isWLocalizationEquivalence
        b
        (underSliceLeftRoofRightEval A (saturatedEdgeMarking ell) x)
        (underSliceLeftRoofOverAReplacementProj ell x)
        (underSliceLeftRoofToOverAReplacement ell x)
        (underSliceLeftRoofToOverAReplacement_comp_proj ell x)
        (underSliceLeftRoofToOverAReplacement_leftAnodyne ell x)))
    hdA

/-- **Group 2 (`overSliceRightRoof`) `hfib` reduction from over-`A` fiber groupoidification and
over-`A` descent `d_A`**: discharges `ψ`, `hψ`, and `hcomm` unconditionally using
`overSliceRightRoofOverL_equivalences` (Section 2b) and `DirectRoofDescent` fiberwise pullback
stability of `RightFibration` equivalences. -/
theorem overSliceRightRoof_hfib_of_overA_groupoidification_and_overADescent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hFibGroupoid :
      have : SSet.InnerFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)) :=
        SSet.quasicategory_of_innerFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
      have : RightFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofOverAReplacementProj ell x)) :=
        rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback (endpointVertex A.obj b)
            (overSliceRightRoofOverAReplacementProj ell x)) :=
        quasicategory_of_rightFibration
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofOverAReplacementProj ell x))
      MappingQuasicategoryLocalizationProperty
        (allEdgesMarking (pullback (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (ObjectProperty.homMk
          (pullback.lift
            (pullback.fst (endpointVertex A.obj b)
              (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
            (pullback.snd (endpointVertex A.obj b)
              (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
              overSliceRightRoofToOverAReplacement ell x)
            (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj,
              pullback.condition])) :
          (⟨pullback (endpointVertex A.obj b)
              (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x),
              inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback (endpointVertex A.obj b)
              (overSliceRightRoofOverAReplacementProj ell x), inferInstance⟩))
    (hdA :
      have : SSet.Quasicategory (overSliceRightRoofOverAReplacement ell x) :=
        quasicategory_of_rightFibration (overSliceRightRoofOverAReplacementProj ell x)
      have : RightFibration
          (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x)) :=
        rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback ell.hom (overSliceRightRoofOverLReplacementProj ell x)) :=
        quasicategory_of_rightFibration
          (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overSliceRightRoofOverAToOverLPullback ell x) :
          (⟨overSliceRightRoofOverAReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback ell.hom (overSliceRightRoofOverLReplacementProj ell x), inferInstance⟩)) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
  refine MarkedCartesianLifts.overSliceRightRoof_hfib_of_allEdges_localization ell x b ?_
  let xL := ell.hom.app (op ⦋0⦌) x
  let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
  let pA := overSliceRightRoofOverAReplacementProj ell x
  let pL := overSliceRightRoofOverLReplacementProj ell x
  let pUR := overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) xL
  let pPbL := pullback.fst ell.hom pL
  let p₂ := pullback.fst ell.hom pUR
  have : RightFibration pPbL := rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom pL)
  have : RightFibration p₂ := rightFibration_of_isPullback (IsPullback.of_hasPullback ell.hom pUR)
  have : RightFibration (pullback.fst (endpointVertex A.obj b) pA) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : RightFibration (pullback.fst (endpointVertex A.obj b) pPbL) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : RightFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
    rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
  have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
    (qcatIsofibration_pullback_fst _ _
      (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
    SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) pA) :=
    quasicategory_of_rightFibration (pullback.fst (endpointVertex A.obj b) pA)
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) pPbL) :=
    quasicategory_of_rightFibration (pullback.fst (endpointVertex A.obj b) pPbL)
  have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
    quasicategory_of_rightFibration (pullback.fst (endpointVertex A.obj b) p₂)
  have hdA_proj : overSliceRightRoofOverAToOverLPullback ell x ≫ pPbL = pA :=
    rightFibrantReplacementLift_comp_proj _ _ _ (pullback.lift_fst _ _ _)
  have hΨR_eq := (overSliceRightRoofOverL_equivalences ell x).2
  have hPbΨR_eq :=
    DirectRoofDescent.isBicategoricalEquivalence_pullback_of_rightFibrations_over_base ell.hom
      pL pUR (overSliceRightRoofOverLToTargetRoof ell x)
      (overSliceRightRoofOverLToTargetRoof_comp_proj ell x) hΨR_eq
  have hFib_dA :=
    DirectRoofDescent.isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_rightFibration
      pA pPbL (overSliceRightRoofOverAToOverLPullback ell x) hdA_proj hdA b
  have hFib_ΨR :=
    DirectRoofDescent.isBicategoricalEquivalence_fiber_of_isBicategoricalEquivalence_rightFibration
      pPbL p₂
      (pullback.lift pPbL
        (pullback.snd ell.hom pL ≫ overSliceRightRoofOverLToTargetRoof ell x)
        (by rw [Category.assoc, overSliceRightRoofOverLToTargetRoof_comp_proj, pullback.condition]))
      (pullback.lift_fst _ _ _) hPbΨR_eq b
  let jb :
      (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b) pA, inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
        (pullback.snd (endpointVertex A.obj b) p₁ ≫ overSliceRightRoofToOverAReplacement ell x)
        (by rw [Category.assoc, overSliceRightRoofToOverAReplacement_comp_proj, pullback.condition]))
  let dAb :
      (⟨pullback (endpointVertex A.obj b) pA, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b) pPbL, inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst (endpointVertex A.obj b) pA)
        (pullback.snd (endpointVertex A.obj b) pA ≫ overSliceRightRoofOverAToOverLPullback ell x)
        (by rw [Category.assoc, hdA_proj, pullback.condition]))
  let ΨPb_b :
      (⟨pullback (endpointVertex A.obj b) pPbL, inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩ :=
    ObjectProperty.homMk
      (pullback.lift (pullback.fst (endpointVertex A.obj b) pPbL)
        (pullback.snd (endpointVertex A.obj b) pPbL ≫
          pullback.lift pPbL
            (pullback.snd ell.hom pL ≫ overSliceRightRoofOverLToTargetRoof ell x)
            (by rw [Category.assoc, overSliceRightRoofOverLToTargetRoof_comp_proj, pullback.condition]))
        (by rw [Category.assoc, pullback.lift_fst, pullback.condition]))
  have hcomp_total :
      overSliceRightRoofToOverAReplacement ell x ≫
        overSliceRightRoofOverAToOverLPullback ell x ≫
        pullback.lift pPbL
          (pullback.snd ell.hom pL ≫ overSliceRightRoofOverLToTargetRoof ell x)
          (by rw [Category.assoc, overSliceRightRoofOverLToTargetRoof_comp_proj, pullback.condition]) =
      overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
        (saturatedEdgeMarking_inverts ell) x := by
    rw [← Category.assoc]
    have h1 : overSliceRightRoofToOverAReplacement ell x ≫
        overSliceRightRoofOverAToOverLPullback ell x =
        pullback.lift p₁ (overSliceRightRoofToOverLReplacement ell x)
          (toRightFibrantReplacement_comp_proj _).symm :=
      toRightFibrantReplacement_comp_lift _ _ _ (pullback.lift_fst _ _ _)
    rw [h1]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      change pullback.lift p₁ (overSliceRightRoofToOverLReplacement ell x) _ ≫
          pullback.fst ell.hom pL = _
      rw [pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
      change (pullback.lift p₁ (overSliceRightRoofToOverLReplacement ell x) _ ≫
          pullback.snd ell.hom pL) ≫ overSliceRightRoofOverLToTargetRoof ell x = _
      rw [pullback.lift_snd, overSliceRightRoofToOverLReplacement_comp_toTargetRoof]
  have hfac :
      jb ≫ dAb ≫ ΨPb_b =
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    apply pullback.hom_ext
    · change ((jb.hom ≫ dAb.hom) ≫ ΨPb_b.hom) ≫ pullback.fst _ _ = _
      simp [jb, dAb, ΨPb_b]
    · change ((jb.hom ≫ dAb.hom) ≫ ΨPb_b.hom) ≫ pullback.snd _ _ = _
      dsimp only [jb, dAb, ΨPb_b]
      simp only [Category.assoc]
      change pullback.lift _ _ _ ≫ pullback.lift _ _ _ ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ =
        pullback.lift _ _ _ ≫ pullback.snd _ _
      simp only [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]
      exact congrArg (pullback.snd (endpointVertex A.obj b) p₁ ≫ ·) hcomp_total
  have hLoc := mappingLocalization_comp_of_isBicategoricalEquivalence
    (allEdgesMarking (pullback (endpointVertex A.obj b) p₁)) jb (dAb ≫ ΨPb_b)
    hFibGroupoid (hFib_dA.comp hFib_ΨR)
  rw [hfac] at hLoc
  exact hLoc

/-- **Group 2 (`overSliceRightRoof`) `hfib` reduction purely to `hProper` and over-`A` descent `d_A`**:
discharges `hPull` unconditionally via `DirectRoofDescent.edgeSourceFiberTarget_pullback_rightAnodyne_isWLocalizationEquivalence`
and discharges `ψ`, `hψ`, and `hcomm` unconditionally via `overSliceRightRoofOverL_equivalences`. -/
theorem overSliceRightRoof_hfib_of_proper_and_overADescent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x b : A.obj _⦋0⦌)
    (hProper :
      IsWLocalizationEquivalence
        (allEdges (pullback (endpointVertex A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (allEdges (pullback (edgeSourceFiberTarget A.obj b)
          (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)))
        (pullback.lift
          (pullback.fst (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x) ≫
            edgeSourceFiberBasepointHom A.obj b)
          (pullback.snd (endpointVertex A.obj b)
            (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x))
          (by rw [Category.assoc, edgeSourceFiberBasepointHom_comp_target, pullback.condition]))
        (fun _ _ ↦ trivial))
    (hdA :
      have : SSet.Quasicategory (overSliceRightRoofOverAReplacement ell x) :=
        quasicategory_of_rightFibration (overSliceRightRoofOverAReplacementProj ell x)
      have : RightFibration
          (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x)) :=
        rightFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      have : SSet.Quasicategory
          (pullback ell.hom (overSliceRightRoofOverLReplacementProj ell x)) :=
        quasicategory_of_rightFibration
          (pullback.fst ell.hom (overSliceRightRoofOverLReplacementProj ell x))
      IsBicategoricalEquivalence
        (ObjectProperty.homMk (overSliceRightRoofOverAToOverLPullback ell x) :
          (⟨overSliceRightRoofOverAReplacement ell x, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨pullback ell.hom (overSliceRightRoofOverLReplacementProj ell x), inferInstance⟩)) :
    let p₁ := overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x
    let p₂ := pullback.fst ell.hom
      (overSliceRightRoofLeftEval L (equivEdgeMarking L.obj) (ell.hom.app (op ⦋0⦌) x))
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₁) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₁
        (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)).innerFibration
    have : SSet.InnerFibration (pullback.fst (endpointVertex A.obj b) p₂) :=
      (qcatIsofibration_pullback_fst (endpointVertex A.obj b) p₂
        (qcatIsofibration_pullback_fst _ _
          (overSliceRightRoofLeftEval_qcatIsofibration L (ell.hom.app (op ⦋0⦌) x)))).innerFibration
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₁) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₁)
    have : SSet.Quasicategory (pullback (endpointVertex A.obj b) p₂) :=
      SSet.quasicategory_of_innerFibration (pullback.fst (endpointVertex A.obj b) p₂)
    MappingQuasicategoryLocalizationProperty
      (pullbackEdgeMarkingAlong (pullback.snd (endpointVertex A.obj b) p₁)
        (overSliceRightRoofMarking A (saturatedEdgeMarking ell) x))
      (ObjectProperty.homMk
        (pullback.lift (pullback.fst (endpointVertex A.obj b) p₁)
          (pullback.snd (endpointVertex A.obj b) p₁ ≫
            overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
              (saturatedEdgeMarking_inverts ell) x)
          (by
            rw [Category.assoc]
            have hφ : overSliceRightRoofToLeftPullback ell (saturatedEdgeMarking ell)
                (saturatedEdgeMarking_inverts ell) x ≫ p₂ = p₁ := pullback.lift_fst _ _ _
            rw [hφ, pullback.condition])) :
        (⟨pullback (endpointVertex A.obj b) p₁, inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨pullback (endpointVertex A.obj b) p₂, inferInstance⟩) :=
  overSliceRightRoof_hfib_of_overA_groupoidification_and_overADescent ell x b
    (rightAnodyne_fiber_allEdges_localization_of_underSlice_proper_and_pullback
      (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
      (overSliceRightRoofLeftEval_qcatIsofibration_saturated ell x)
      (overSliceRightRoofOverAReplacementProj ell x)
      (overSliceRightRoofToOverAReplacement ell x)
      (overSliceRightRoofToOverAReplacement_comp_proj ell x)
      b hProper
      (DirectRoofDescent.edgeSourceFiberTarget_pullback_rightAnodyne_isWLocalizationEquivalence
        A b
        (overSliceRightRoofLeftEval A (saturatedEdgeMarking ell) x)
        (overSliceRightRoofOverAReplacementProj ell x)
        (overSliceRightRoofToOverAReplacement ell x)
        (overSliceRightRoofToOverAReplacement_comp_proj ell x)
        (overSliceRightRoofToOverAReplacement_rightAnodyne ell x)))
    hdA

/-- **Level 1 under-slice `hfib` reduction purely to `hSmooth` and over-`A_{x₀/}` descent `d_A`**:
specializes `underSliceLeftRoof_hfib_of_smooth_and_overADescent` to the induced under-slice
morphism `A_{x₀/} ⟶ L_{ell x₀ /}`. -/
abbrev underSlice_underSliceLeftRoof_hfib_of_smooth_and_overADescent
    {A L : SSet.QCat.{u}} (ell : A ⟶ L) (x₀ : A.obj _⦋0⦌) :=
  @underSliceLeftRoof_hfib_of_smooth_and_overADescent.{u}
    ⟨edgeSourceFiber A.obj x₀, quasicategory_of_leftFibration (edgeSourceFiberTarget A.obj x₀)⟩
    ⟨edgeSourceFiber L.obj (ell.hom.app (op ⦋0⦌) x₀),
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.hom.app (op ⦋0⦌) x₀))⟩
    (ObjectProperty.homMk (edgeSourceFiberMap ell.hom x₀))

/-- Direct-DG Level 0 Group 1 (`underSliceLeftRoof`) `hfib` reduction purely to `hSmooth` and over-`A` descent `d_A`. -/
abbrev directDG_underSliceLeftRoof_hfib_of_smooth_and_overADescent :=
  @underSliceLeftRoof_hfib_of_smooth_and_overADescent.{1}
    directDGHomotopyCoherentNerveQCat directDGEquivalenceForcingQCat
    directDGCoherentNerveToLocalizedQCatMap

/-- Direct-DG Level 0 Group 2 (`overSliceRightRoof`) `hfib` reduction purely to `hProper` and over-`A` descent `d_A`. -/
abbrev directDG_overSliceRightRoof_hfib_of_proper_and_overADescent :=
  @overSliceRightRoof_hfib_of_proper_and_overADescent.{1}
    directDGHomotopyCoherentNerveQCat directDGEquivalenceForcingQCat
    directDGCoherentNerveToLocalizedQCatMap

/-- Direct-DG Level 1 under-slice `hfib` reduction purely to `hSmooth` and over-`A_{x₀/}` descent `d_A`. -/
abbrev directDG_underSlice_underSliceLeftRoof_hfib_of_smooth_and_overADescent :=
  @underSlice_underSliceLeftRoof_hfib_of_smooth_and_overADescent.{1}
    directDGHomotopyCoherentNerveQCat directDGEquivalenceForcingQCat
    directDGCoherentNerveToLocalizedQCatMap

end OverADescentReductionForHFib

end LeanLCAExactChallenge.Infinity.DirectRoofFiberClosure

end
