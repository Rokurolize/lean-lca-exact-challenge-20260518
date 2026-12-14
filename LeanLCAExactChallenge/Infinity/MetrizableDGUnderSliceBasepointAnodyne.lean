import LeanLCAExactChallenge.Infinity.MetrizableDGUnderSliceLocalization
import LeanLCAExactChallenge.Infinity.QCatLeftFibrationFiberwiseEquiv

/-!
# Under-Slice & Over-Slice Basepoint Anodyne Inclusions and Fibrant Replacement Equivalences

This file proves:

1. **Section 1 (Left-Anodyne Under-Slice Basepoint Inclusion)**:
   For any simplicial set `Q` and vertex `x : Q _⦋0⦌`, the canonical basepoint inclusion
   `edgeSourceFiberBasepointHom Q x : Δ[0] ⟶ edgeSourceFiber Q x` (picking out `id_x`)
   belongs to `leftAnodyneExtensions`, and hence has the left lifting property against every
   `LeftFibration`. The proof realizes `edgeSourceFiberBasepointHom Q x` as a retract of the
   pushout-product `(δ₁ : Δ[0] ⟶ Δ[1]) □ edgeSourceFiberBasepointHom Q x` using the canonical
   contraction `edgeSourceFiberContraction Q x`.

2. **Section 2 (Total-Space & Fiberwise Equivalences for Left-Fibrant Replacements)**:
   For any map `ell : A.obj ⟶ L.obj` between quasicategories, vertex `K : A.obj _⦋0⦌`,
   left fibration `p : E ⟶ L.obj`, left-anodyne map `j : edgeSourceFiber A.obj K ⟶ E`, and
   comparison map `Φ : E ⟶ edgeSourceFiber L.obj (ell K)` over `L.obj` with
   `j ≫ Φ = edgeSourceFiberMap ell K`, `Φ` is a bicategorical equivalence on total spaces AND
   on every fiber over `b : L.obj _⦋0⦌`.

3. **Section 3 (Dual Over-Slice Right-Anodyne Basepoint & Dual Equivalences)**:
   Defines `rightAnodyneExtensions := rightFibrations.llp`, proves exact simplicial-opposite
   duality `rightAnodyneExtensions i ↔ leftAnodyneExtensions (SSet.opFunctor.map i)`, proves
   that `overSliceBasepointHom Q x : Δ[0] ⟶ overSliceObj Q x` is right anodyne, and deduces
   the dual total-space and fiberwise bicategorical equivalence theorems for right-fibrant
   replacements of `overSliceMap ell K` over `L.obj`.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open Opposite
open scoped Simplicial
open LeanLCAExactChallenge.Infinity
open LeanLCAExactChallenge.Infinity.UnderSliceLocalization

namespace LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne

universe u

/-! ## Section 1: Left-Anodyne Basepoint Inclusion for Under-Slices (`edgeSourceFiber`) -/

section UnderSliceBasepointAnodyne

/-- The canonical basepoint inclusion `Δ[0] ⟶ edgeSourceFiber Q x` selecting the identity edge
`edgeSourceFiberBasepoint Q x`. -/
def edgeSourceFiberBasepointHom (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ edgeSourceFiber Q x :=
  SSet.yonedaEquiv.symm (edgeSourceFiberBasepoint Q x)

/-- Any map into `Δ[0]` equals `toDeltaZero`. -/
lemma eq_toDeltaZero {X : SSet.{u}} (f : X ⟶ (Δ[0] : SSet.{u})) :
    f = toDeltaZero X := by
  ext

/-- Any map out of `Δ[0]` is a monomorphism in `SSet`. -/
lemma mono_of_dom_deltaZero {X : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ X) : Mono b := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro s t _
  apply SSet.stdSimplex.ext
  intro i
  exact Fin.ext (by omega)

/-- `SSet.const (SSet.yonedaEquiv b)` equals `toDeltaZero X ≫ b`. -/
lemma const_yonedaEquiv_eq_toDeltaZero_comp {X Y : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ Y) :
    SSet.const (X := X) (SSet.yonedaEquiv b) = toDeltaZero X ≫ b := by
  ext U s
  change Y.map (SimplexCategory.const _ ⦋0⦌ 0).op (SSet.yonedaEquiv b) =
    b.app U ((toDeltaZero X).app U s)
  have h0 : (toDeltaZero X).app U s =
      (Δ[0] : SSet.{u}).map (SimplexCategory.const _ ⦋0⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) := by
    apply SSet.stdSimplex.ext
    intro i
    exact Fin.ext (by omega)
  rw [h0]
  exact (ConcreteCategory.congr_hom (b.naturality (SimplexCategory.const _ ⦋0⦌ 0).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).symm

/-- Any basepoint inclusion `b : Δ[0] ⟶ X` admitting a strong contraction
`H : Δ[1] ⊗ X ⟶ X` (constant at `b` on `{0} ⊗ X` and on `Δ[1] ⊗ {b}`, and the identity on
`{1} ⊗ X`) belongs to `leftAnodyneExtensions`.

Proof: `b` is a retract of the pushout-product `(δ₁ : Δ[0] ⟶ Δ[1]) □ b`, which lies in
`leftAnodyneExtensions` because `δ₁ ∈ leftAnodyneExtensions` and `b` is a monomorphism. -/
theorem leftAnodyneExtensions_of_contraction {X : SSet.{u}}
    (b : (Δ[0] : SSet.{u}) ⟶ X)
    (H : (Δ[1] : SSet.{u}) ⊗ X ⟶ X)
    (h0 : (SSet.stdSimplex.δ (1 : Fin 2) ▷ X) ≫ H =
      toDeltaZero ((Δ[0] : SSet.{u}) ⊗ X) ≫ b)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X) ≫ H = 𝟙 X)
    (hb : ((Δ[1] : SSet.{u}) ◁ b) ≫ H =
      toDeltaZero ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ≫ b) :
    leftAnodyneExtensions b := by
  have : Mono b := mono_of_dom_deltaZero b
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) b
  have hsq : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_pushoutObjObjι' sq deltaOne_mem_leftAnodyneExtensions
  let iTop : (Δ[0] : SSet.{u}) ⟶ sq.pt :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[0] : SSet.{u})) ≫ sq.inl
  let rTop : sq.pt ⟶ (Δ[0] : SSet.{u}) := toDeltaZero sq.pt
  let iBot : X ⟶ (Δ[1] : SSet.{u}) ⊗ X :=
    CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X)
  let rBot : (Δ[1] : SSet.{u}) ⊗ X ⟶ X := H
  have hret : RetractArrow b sq.ι :=
    { i := Arrow.homMk iTop iBot (by
        dsimp only [iTop, iBot, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
        rw [Category.assoc, sq.inl_ι]
        change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 (Δ[0] : SSet.{u})) ≫
            ((Δ[1] : SSet.{u}) ◁ b) =
          b ≫ CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 X)
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
            CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
          ext U s
          rfl
        · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
            CartesianMonoidalCategory.lift_snd, Category.comp_id])
      r := Arrow.homMk rTop rBot (by
        dsimp only [rTop, rBot, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]
        apply sq.isPushout.hom_ext
        · rw [sq.inl_ι_assoc]
          change sq.inl ≫ toDeltaZero sq.pt ≫ b = ((Δ[1] : SSet.{u}) ◁ b) ≫ H
          rw [hb, ← Category.assoc]
          exact congrArg (· ≫ b) ((eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
        · rw [sq.inr_ι_assoc]
          change sq.inr ≫ toDeltaZero sq.pt ≫ b = (SSet.stdSimplex.δ (1 : Fin 2) ▷ X) ≫ H
          rw [h0, ← Category.assoc]
          exact congrArg (· ≫ b) ((eq_toDeltaZero _).trans (eq_toDeltaZero _).symm))
      retract := by
        apply Arrow.hom_ext
        · dsimp only [iTop, rTop, Arrow.mk_left, Arrow.comp_left, Arrow.id_left,
            Arrow.homMk_left]
          exact (eq_toDeltaZero (iTop ≫ rTop)).trans (eq_toDeltaZero (𝟙 (Δ[0] : SSet.{u}))).symm
        · dsimp only [iBot, rBot, Arrow.mk_right, Arrow.comp_right, Arrow.id_right,
            Arrow.homMk_right]
          exact h1 }
  exact MorphismProperty.of_retract hret hsq

/-- Uncurried evaluation of `edgeSourceFiberBasepointHom Q x ≫ edgeSourceFiberToHom Q x`. -/
lemma edgeSourceFiberBasepointHom_comp_toHom (Q : SSet.{u}) (x : Q _⦋0⦌) :
    edgeSourceFiberBasepointHom Q x ≫ edgeSourceFiberToHom Q x =
      MonoidalClosed.curry (SSet.const (X := (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) x) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  dsimp only [edgeSourceFiberBasepointHom]
  rw [Equiv.apply_symm_apply]
  have hbp : (edgeSourceFiberToHom Q x).app (op ⦋0⦌) (edgeSourceFiberBasepoint Q x) =
      SSet.yonedaEquiv
        (MonoidalClosed.curry (SSet.const (X := (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) x)) := by
    let u : (Δ[0] : SSet.{u}) ⟶ edgeSourceFiber Q x :=
      pullback.lift (𝟙 (Δ[0] : SSet.{u}))
        (MonoidalClosed.curry (SSet.const (X := (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) x))
        (by
          ext U t
          rfl)
    have h : u ≫ edgeSourceFiberToHom Q x =
        MonoidalClosed.curry (SSet.const (X := (Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) x) :=
      pullback.lift_snd _ _ _
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_comp] at h'
    have h0 : SSet.stdSimplex.const 0 0 (op ⦋0⦌) =
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :=
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    have hbp_eq : edgeSourceFiberBasepoint Q x = SSet.yonedaEquiv u := by
      change u.app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌)) =
        u.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
      rw [h0]
    rw [hbp_eq]
    exact h'
  exact hbp

/-- Along `Δ[1] ⊗ {id_x}`, `edgeSourceFiberContraction Q x` is constant at `id_x`. -/
lemma edgeSourceFiberContraction_basepoint (Q : SSet.{u}) (x : Q _⦋0⦌) :
    ((Δ[1] : SSet.{u}) ◁ edgeSourceFiberBasepointHom Q x) ≫
      edgeSourceFiberContraction Q x =
      toDeltaZero ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ≫
        edgeSourceFiberBasepointHom Q x := by
  apply pullback.hom_ext
  · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
  · change ((Δ[1] : SSet.{u}) ◁ edgeSourceFiberBasepointHom Q x) ≫
        edgeSourceFiberContraction Q x ≫ edgeSourceFiberToHom Q x =
      toDeltaZero ((Δ[1] : SSet.{u}) ⊗ (Δ[0] : SSet.{u})) ≫
        edgeSourceFiberBasepointHom Q x ≫ edgeSourceFiberToHom Q x
    have hcontr : edgeSourceFiberContraction Q x ≫ edgeSourceFiberToHom Q x =
        MonoidalClosed.curry
          ((α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (edgeSourceFiber Q x)).inv ≫
            (minDeltaOne ▷ edgeSourceFiber Q x) ≫
              MonoidalClosed.uncurry (edgeSourceFiberToHom Q x)) :=
      pullback.lift_snd _ _ _
    rw [hcontr, edgeSourceFiberBasepointHom_comp_toHom]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    have hL : ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ edgeSourceFiberBasepointHom Q x)) ≫
        (α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (edgeSourceFiber Q x)).inv ≫
        (minDeltaOne ▷ edgeSourceFiber Q x) ≫
        MonoidalClosed.uncurry (edgeSourceFiberToHom Q x) =
        ((α_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})).inv ≫
          (minDeltaOne ▷ (Δ[0] : SSet.{u}))) ≫
          MonoidalClosed.uncurry (edgeSourceFiberBasepointHom Q x ≫ edgeSourceFiberToHom Q x) := by
      rw [MonoidalClosed.uncurry_natural_left, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      congr 1
    rw [hL, edgeSourceFiberBasepointHom_comp_toHom, MonoidalClosed.uncurry_curry]
    ext U ⟨τ, ⟨α, t⟩⟩
    change Q.map _ x = Q.map _ x
    congr 1

/-- **Main Theorem 1**: For any simplicial set `Q` and vertex `x : Q _⦋0⦌`, the basepoint
inclusion `edgeSourceFiberBasepointHom Q x : Δ[0] ⟶ edgeSourceFiber Q x` is a left anodyne
extension. -/
theorem edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions
    (Q : SSet.{u}) (x : Q _⦋0⦌) :
    leftAnodyneExtensions (edgeSourceFiberBasepointHom Q x) := by
  refine leftAnodyneExtensions_of_contraction
    (edgeSourceFiberBasepointHom Q x) (edgeSourceFiberContraction Q x) ?_ ?_ ?_
  · rw [edgeSourceFiberContraction_zero Q x]
    simpa only [edgeSourceFiberBasepointHom, Equiv.apply_symm_apply] using
      const_yonedaEquiv_eq_toDeltaZero_comp (X := (Δ[0] : SSet.{u}) ⊗ edgeSourceFiber Q x)
        (edgeSourceFiberBasepointHom Q x)
  · exact edgeSourceFiberContraction_one Q x
  · exact edgeSourceFiberContraction_basepoint Q x

/-- `edgeSourceFiberBasepointHom Q x : Δ[0] ⟶ edgeSourceFiber Q x` has the left lifting property
against every `LeftFibration`. -/
theorem edgeSourceFiberBasepointHom_hasLiftingProperty
    (Q : SSet.{u}) (x : Q _⦋0⦌) {E B : SSet.{u}} (p : E ⟶ B) [LeftFibration p] :
    HasLiftingProperty (edgeSourceFiberBasepointHom Q x) p :=
  leftAnodyneExtensions_hasLiftingProperty
    (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions Q x)

/-- `edgeSourceFiberMap ell x` preserves the canonical basepoint inclusion. -/
lemma edgeSourceFiberBasepointHom_comp_map {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    edgeSourceFiberBasepointHom A x ≫ edgeSourceFiberMap ell x =
      edgeSourceFiberBasepointHom L (ell.app (op ⦋0⦌) x) := by
  apply pullback.hom_ext
  · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
  · change edgeSourceFiberBasepointHom A x ≫
        edgeSourceFiberMap ell x ≫ edgeSourceFiberToHom L (ell.app (op ⦋0⦌) x) =
      edgeSourceFiberBasepointHom L (ell.app (op ⦋0⦌) x) ≫
        edgeSourceFiberToHom L (ell.app (op ⦋0⦌) x)
    have hsnd : edgeSourceFiberMap ell x ≫ edgeSourceFiberToHom L (ell.app (op ⦋0⦌) x) =
        edgeSourceFiberToHom A x ≫ (ihom (Δ[1] : SSet.{u})).map ell :=
      pullback.lift_snd _ _ _
    rw [hsnd, ← Category.assoc, edgeSourceFiberBasepointHom_comp_toHom,
      edgeSourceFiberBasepointHom_comp_toHom]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_curry]
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    rintro ⟨τ, t⟩
    exact ConcreteCategory.congr_hom (ell.naturality (SimplexCategory.const U.unop ⦋0⦌ 0).op) x

end UnderSliceBasepointAnodyne

/-! ## Section 2: Total-Space & Fiberwise Equivalences for Left-Fibrant Replacements -/

section LeftFibrationEquivalenceFromLeftAnodyne

/-- Local helper: if two edges in a quasicategory have the same underlying 1-simplex and one is
an equivalence, then so is the other. -/
private lemma edgeIsEquivalence_of_edge_eq_here {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e : SSet.Edge x y} {e' : SSet.Edge x' y'}
    (h : e.edge = e'.edge) (he' : EdgeIsEquivalence e') : EdgeIsEquivalence e := by
  have hx : x = x' := by rw [← e.src_eq, h, e'.src_eq]
  have hy : y = y' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  subst hx; subst hy
  have hee' : e = e' := SSet.Edge.ext h
  rwa [hee']

/-- Local helper: identity edges in any quasicategory are equivalences. -/
private lemma edgeIsEquivalence_id_here {Q : SSet.{u}} [SSet.Quasicategory Q] (x : Q _⦋0⦌) :
    EdgeIsEquivalence (SSet.Edge.id x) := by
  change IsIso (SSet.Truncated.HomotopyCategory.homMk
    (SSet.Truncated.Edge.id (X := (SSet.truncation 2).obj Q) x))
  rw [SSet.Truncated.HomotopyCategory.homMk_id]
  infer_instance

/-- Given two maps `f g : E ⟶ E'` over `B` (with `p' : E' ⟶ B` a left fibration over a
quasicategory `B`) and a fiberwise homotopy `H : Δ[1] ⊗ E ⟶ E'` from `f` (at vertex `0`) to
`g` (at vertex `1`) satisfying `H ≫ p' = snd ≫ p`, produce a 2-isomorphism `f ≅ g` in
`SSet.QCat.bicategory.homCategory`. -/
noncomputable def twoIsoOfFiberwiseHomotopyLeftFibration
    {B : SSet.QCat.{u}} {E E' : SSet.QCat.{u}}
    (p : E.obj ⟶ B.obj) (p' : E'.obj ⟶ B.obj) [LeftFibration p']
    {f g : E ⟶ E'}
    (H : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ E'.obj)
    (h0 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) ≫ H = f.hom)
    (h1 : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) ≫ H = g.hom)
    (hproj : H ≫ p' = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E.obj ≫ p) :
    letI : Category (E ⟶ E') := SSet.QCat.bicategory.homCategory E E'
    f ≅ g := by
  haveI : SSet.Quasicategory B.obj := B.property
  let H' : E.obj ⊗ (Δ[1] : SSet.{u}) ⟶ E'.obj := (β_ E.obj (Δ[1] : SSet.{u})).hom ≫ H
  let e_raw : ((ihom E.obj).obj E'.obj) _⦋1⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.curry H')
  have hsrc : ((ihom E.obj).obj E'.obj).δ (1 : Fin 2) e_raw =
      SSet.unitHomEquiv ((ihom E.obj).obj E'.obj) (MonoidalClosed.curry' f.hom) := by
    have hδ : SSet.stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry H' =
        MonoidalClosed.curry ((E.obj ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ H') := by
      rw [← MonoidalClosed.curry_natural_left]
    have hleft : (E.obj ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ H' =
        CartesianMonoidalCategory.fst E.obj (Δ[0] : SSet.{u}) ≫ f.hom := by
      have hfactor : (E.obj ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ (β_ E.obj (Δ[1] : SSet.{u})).hom =
          CartesianMonoidalCategory.fst E.obj (Δ[0] : SSet.{u}) ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E.obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · ext U ⟨x, s⟩
          apply SSet.stdSimplex.ext
          intro i
          change (Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 0
          have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
          rw [hs]
          rfl
        · ext U ⟨x, s⟩
          rfl
      dsimp only [H']
      rw [← Category.assoc, hfactor, Category.assoc, h0]
    change ((ihom E.obj).obj E'.obj).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv (MonoidalClosed.curry H')) = _
    have hmap : ((ihom E.obj).obj E'.obj).map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv (MonoidalClosed.curry H')) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry H') := by
      exact (ConcreteCategory.congr_hom
        ((MonoidalClosed.curry H').naturality (SimplexCategory.δ (1 : Fin 2)).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
    rw [hmap]
    have hcomp : SSet.stdSimplex.δ (1 : Fin 2) ≫ MonoidalClosed.curry H' =
        SSet.yonedaEquiv.symm
          (SSet.unitHomEquiv ((ihom E.obj).obj E'.obj) (MonoidalClosed.curry' f.hom)) := by
      rw [hδ, hleft]
      apply MonoidalClosed.uncurry_injective
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      rintro ⟨x, s⟩
      rfl
    rw [hcomp, Equiv.apply_symm_apply]
  have htgt : ((ihom E.obj).obj E'.obj).δ (0 : Fin 2) e_raw =
      SSet.unitHomEquiv ((ihom E.obj).obj E'.obj) (MonoidalClosed.curry' g.hom) := by
    have hδ : SSet.stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry H' =
        MonoidalClosed.curry ((E.obj ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H') := by
      rw [← MonoidalClosed.curry_natural_left]
    have hright : (E.obj ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H' =
        CartesianMonoidalCategory.fst E.obj (Δ[0] : SSet.{u}) ≫ g.hom := by
      have hfactor : (E.obj ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ (β_ E.obj (Δ[1] : SSet.{u})).hom =
          CartesianMonoidalCategory.fst E.obj (Δ[0] : SSet.{u}) ≫
            CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E.obj) := by
        apply CartesianMonoidalCategory.hom_ext
        · ext U ⟨x, s⟩
          apply SSet.stdSimplex.ext
          intro i
          change (Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 1
          have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
          rw [hs]
          rfl
        · ext U ⟨x, s⟩
          rfl
      dsimp only [H']
      rw [← Category.assoc, hfactor, Category.assoc, h1]
    change ((ihom E.obj).obj E'.obj).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv (MonoidalClosed.curry H')) = _
    have hmap : ((ihom E.obj).obj E'.obj).map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv (MonoidalClosed.curry H')) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry H') := by
      exact (ConcreteCategory.congr_hom
        ((MonoidalClosed.curry H').naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
    rw [hmap]
    have hcomp : SSet.stdSimplex.δ (0 : Fin 2) ≫ MonoidalClosed.curry H' =
        SSet.yonedaEquiv.symm
          (SSet.unitHomEquiv ((ihom E.obj).obj E'.obj) (MonoidalClosed.curry' g.hom)) := by
      rw [hδ, hright]
      apply MonoidalClosed.uncurry_injective
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      rintro ⟨x, s⟩
      rfl
    rw [hcomp, Equiv.apply_symm_apply]
  let e : SSet.Edge
      (SSet.unitHomEquiv ((ihom E.obj).obj E'.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom E.obj).obj E'.obj) (MonoidalClosed.curry' g.hom)) :=
    { edge := e_raw
      src_eq := hsrc
      tgt_eq := htgt }
  refine twoIsoOfInternalHomPointwiseEquivalence e ?_
  intro z
  apply LeftFibration.edgeIsEquivalence_of_map p' (internalHomEdgeApp e z)
  have hdeg : ((internalHomEdgeApp e z).map p').edge =
      (SSet.Edge.id (p.app (op ⦋0⦌) z)).edge := by
    let pt : ((Δ[1] : SSet.{u}) ⊗ E.obj).obj (op ⦋1⦌) :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z)
    have hpt : (internalHomEdgeApp e z).edge = H.app (op ⦋1⦌) pt := by
      dsimp only [internalHomEdgeApp]
      rw [SSet.Edge.castEndpoints_edge]
      change (internalHomEvaluationAtVertex E.obj E'.obj z).app (op ⦋1⦌)
          (SSet.yonedaEquiv (MonoidalClosed.curry H')) = H.app (op ⦋1⦌) pt
      rw [← SSet.yonedaEquiv_comp]
      rfl
    have hconst_eq : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
      Subsingleton.elim _ _
    change p'.app (op ⦋1⦌) (internalHomEdgeApp e z).edge =
      B.obj.map (SimplexCategory.σ (0 : Fin 1)).op (p.app (op ⦋0⦌) z)
    rw [← hconst_eq]
    rw [hpt]
    have h1 : p'.app (op ⦋1⦌) (H.app (op ⦋1⦌) pt) =
        p.app (op ⦋1⦌) (E.obj.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) :=
      ConcreteCategory.congr_hom
        (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ E.obj ⟶ B.obj ↦ φ.app (op ⦋1⦌))
        hproj) pt
    exact h1.trans
      (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) z)
  exact edgeIsEquivalence_of_edge_eq_here hdeg (edgeIsEquivalence_id_here (p.app (op ⦋0⦌) z))

/-- Construct a fiberwise homotopy `H : Δ[1] ⊗ E ⟶ E` over `B` from `g : E ⟶ E` to `𝟙 E`
given a left-anodyne map `b : K ⟶ E` on which `b ≫ g = b`. -/
lemma exists_fiberwise_homotopy_to_id_of_leftAnodyne
    {K E B : SSet.{u}} {p : E ⟶ B} [LeftFibration p]
    {b : K ⟶ E} (hb : leftAnodyneExtensions b)
    {g : E ⟶ E} (hg_proj : g ≫ p = p) (hg_b : b ≫ g = b) :
    ∃ H : (Δ[1] : SSet.{u}) ⊗ E ⟶ E,
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) ≫ H = g ∧
      CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) ≫ H = 𝟙 E ∧
      H ≫ p = CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E ≫ p := by
  let sq :=
    Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (SSet.boundary.{u} 1).ι b
  have hsq : leftAnodyneExtensions sq.ι :=
    leftAnodyneExtensions_pushoutObjObjι sq hb
  have : HasLiftingProperty sq.ι p := leftAnodyneExtensions_hasLiftingProperty hsq
  let topLeft : ((SSet.boundary.{u} 1 : SSet.{u}) ⊗ E) ⟶ E :=
    { app := fun U ↦ TypeCat.ofHom fun ⟨s, x⟩ ↦
        if SSet.stdSimplex.asOrderHom s.1 0 = 0 then g.app U x else x
      naturality := fun U V f ↦ by
        ext ⟨s, x⟩
        dsimp only [types_comp_apply]
        have hconst : ∀ (a : (SSet.boundary.{u} 1).obj U),
            (SSet.stdSimplex.asOrderHom a.1 0 = 0) ↔
              (SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map f a).1) 0 = 0) := by
          intro a
          have h2 : SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map f a).1) 0 =
              SSet.stdSimplex.asOrderHom a.1 0 := by
            change SSet.stdSimplex.asOrderHom a.1 (f.unop.toOrderHom 0) =
              SSet.stdSimplex.asOrderHom a.1 0
            exact boundaryOne_const_asOrderHom a (f.unop.toOrderHom 0)
          rw [h2]
        change (if SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map f s).1) 0 = 0
            then g.app V (E.map f x) else E.map f x) =
          E.map f (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then g.app U x else x)
        by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
        · have h0' : SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map f s).1) 0 = 0 :=
            (hconst s).mp h0
          simp only [h0, h0', ↓reduceIte]
          exact ConcreteCategory.congr_hom (g.naturality f) x
        · have h0' : ¬ (SSet.stdSimplex.asOrderHom (((SSet.boundary.{u} 1 : SSet.{u}).map f s).1) 0 = 0) :=
            fun hc ↦ h0 ((hconst s).mpr hc)
          simp only [h0, h0', ↓reduceIte] }
  let topRight : ((Δ[1] : SSet.{u}) ⊗ K) ⟶ E :=
    CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) K ≫ b
  have hcompat :
      (((curriedTensor SSet.{u}).map (SSet.boundary.{u} 1).ι).app K) ≫ topRight =
        (((curriedTensor SSet.{u}).obj (SSet.boundary.{u} 1 : SSet.{u})).map b) ≫ topLeft := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    rintro ⟨s, k⟩
    change b.app U k =
      if SSet.stdSimplex.asOrderHom s.1 0 = 0 then g.app U (b.app U k) else b.app U k
    by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
    · simp only [h0, ↓reduceIte]
      exact (ConcreteCategory.congr_hom (congrArg (fun φ : K ⟶ E ↦ φ.app U) hg_b) k).symm
    · simp only [h0, ↓reduceIte]
  let topMap : sq.pt ⟶ E := sq.isPushout.desc topRight topLeft hcompat
  have hsqComm : CommSq topMap sq.ι p (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E ≫ p) :=
    ⟨by
      apply sq.isPushout.hom_ext
      · rw [sq.isPushout.inl_desc_assoc, sq.inl_ι_assoc]
        dsimp only [topRight]
        rw [Category.assoc]
        change (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) K ≫ b) ≫ p =
          ((Δ[1] : SSet.{u}) ◁ b) ≫ CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) E ≫ p
        rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc]
      · rw [sq.isPushout.inr_desc_assoc, sq.inr_ι_assoc]
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        rintro ⟨s, x⟩
        change p.app U (if SSet.stdSimplex.asOrderHom s.1 0 = 0 then g.app U x else x) =
          p.app U x
        by_cases h0 : SSet.stdSimplex.asOrderHom s.1 0 = 0
        · simp only [h0, ↓reduceIte]
          exact ConcreteCategory.congr_hom (congrArg (fun φ : E ⟶ B ↦ φ.app U) hg_proj) x
        · simp only [h0, ↓reduceIte]
          ⟩
  refine ⟨hsqComm.lift, ?_, ?_, hsqComm.fac_right⟩
  · let v0 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          ⟨(SSet.stdSimplex.δ (1 : Fin 2)).app U s, by
            intro hsurj
            obtain ⟨i, hi⟩ := hsurj 1
            have : (Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 1 := hi
            have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
            rw [hs] at this
            exact absurd this (by decide)⟩
        naturality := fun U V f ↦ by
          ext s; apply Subtype.ext
          exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ (1 : Fin 2)).naturality f) s }
    have hv0_ι : v0 ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (1 : Fin 2) := rfl
    have hfactor : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) =
        CartesianMonoidalCategory.lift (toDeltaZero E ≫ v0) (𝟙 E) ≫ sq.inr ≫ sq.ι := by
      rw [sq.inr_ι]
      change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E) =
        CartesianMonoidalCategory.lift (toDeltaZero E ≫ v0) (𝟙 E) ≫ ((SSet.boundary.{u} 1).ι ▷ E)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, hv0_ι]
        ext U x
        apply SSet.stdSimplex.ext
        intro i
        rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hfactor, Category.assoc, Category.assoc, hsqComm.fac_left, sq.isPushout.inr_desc]
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app U
        ((toDeltaZero E).app U x)) 0 = 0 then g.app U x else x) = g.app U x
    have h0 : SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (1 : Fin 2)).app U
        ((toDeltaZero E).app U x)) 0 = 0 := rfl
    simp only [h0, ↓reduceIte]
  · let v1 : (Δ[0] : SSet.{u}) ⟶ (SSet.boundary.{u} 1 : SSet.{u}) :=
      { app := fun U ↦ TypeCat.ofHom fun s ↦
          ⟨(SSet.stdSimplex.δ (0 : Fin 2)).app U s, by
            intro hsurj
            obtain ⟨i, hi⟩ := hsurj 0
            have : (Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom s i)) = 0 := hi
            have hs : SSet.stdSimplex.asOrderHom s i = 0 := Fin.ext (by omega)
            rw [hs] at this
            exact absurd this (by decide)⟩
        naturality := fun U V f ↦ by
          ext s; apply Subtype.ext
          exact ConcreteCategory.congr_hom ((SSet.stdSimplex.δ (0 : Fin 2)).naturality f) s }
    have hv1_ι : v1 ≫ (SSet.boundary.{u} 1).ι = SSet.stdSimplex.δ (0 : Fin 2) := rfl
    have hfactor : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) =
        CartesianMonoidalCategory.lift (toDeltaZero E ≫ v1) (𝟙 E) ≫ sq.inr ≫ sq.ι := by
      rw [sq.inr_ι]
      change CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E) =
        CartesianMonoidalCategory.lift (toDeltaZero E ≫ v1) (𝟙 E) ≫ ((SSet.boundary.{u} 1).ι ▷ E)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
          CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst,
          Category.assoc, hv1_ι]
        ext U x
        apply SSet.stdSimplex.ext
        intro i
        rfl
      · rw [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    rw [hfactor, Category.assoc, Category.assoc, hsqComm.fac_left, sq.isPushout.inr_desc]
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 2)).app U
        ((toDeltaZero E).app U x)) 0 = 0 then g.app U x else x) = x
    have h1 : ¬ (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.δ (0 : Fin 2)).app U
        ((toDeltaZero E).app U x)) 0 = 0) := by
      change (1 : Fin 2) ≠ 0
      decide
    simp only [h1, ↓reduceIte]

/-- **General Left-Fibration Equivalence Criterion (Total Space + Every Fiber)**:
Given two left fibrations `p₁ : E₁ ⟶ B`, `p₂ : E₂ ⟶ B` over a quasicategory `B`, a map
`Φ : E₁ ⟶ E₂` over `B`, and left-anodyne maps `b₁ : K ⟶ E₁`, `b₂ : K ⟶ E₂` with `b₁ ≫ Φ = b₂`:
1. `Φ` is a bicategorical equivalence `E₁ ⟶ E₂`, AND
2. for every vertex `b : B _⦋0⦌`, the induced map on fibers
   `pullback p₁ (endpointVertex B b) ⟶ pullback p₂ (endpointVertex B b)` is a bicategorical
   equivalence. -/
theorem isBicategoricalEquivalence_and_fiberwise_of_leftFibration_leftAnodyne
    {B : SSet.QCat.{u}} {K E₁ E₂ : SSet.{u}}
    (p₁ : E₁ ⟶ B.obj) [LeftFibration p₁]
    (p₂ : E₂ ⟶ B.obj) [LeftFibration p₂]
    (Φ : E₁ ⟶ E₂) (hΦ_proj : Φ ≫ p₂ = p₁)
    (b₁ : K ⟶ E₁) (hb₁ : leftAnodyneExtensions b₁)
    (b₂ : K ⟶ E₂) (hb₂ : leftAnodyneExtensions b₂)
    (hΦ_b : b₁ ≫ Φ = b₂) :
    letI : SSet.Quasicategory B.obj := B.property
    letI : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
    letI : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
    IsBicategoricalEquivalence
        (ObjectProperty.homMk Φ : (⟨E₁, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E₂, inferInstance⟩) ∧
      ∀ b : B.obj _⦋0⦌,
        letI : LeftFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
        letI : LeftFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
        letI : SSet.Quasicategory (pullback p₁ (endpointVertex B.obj b)) :=
          quasicategory_of_leftFibration (pullback.snd p₁ (endpointVertex B.obj b))
        letI : SSet.Quasicategory (pullback p₂ (endpointVertex B.obj b)) :=
          quasicategory_of_leftFibration (pullback.snd p₂ (endpointVertex B.obj b))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift (pullback.fst p₁ (endpointVertex B.obj b) ≫ Φ)
              (pullback.snd p₁ (endpointVertex B.obj b))
              (by rw [Category.assoc, hΦ_proj, pullback.condition])) :
            (⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩) := by
  have : SSet.Quasicategory B.obj := B.property
  let : SSet.Quasicategory E₁ := quasicategory_of_leftFibration p₁
  let : SSet.Quasicategory E₂ := quasicategory_of_leftFibration p₂
  have : HasLiftingProperty b₂ p₁ := leftAnodyneExtensions_hasLiftingProperty hb₂
  have hsqΨ : CommSq b₁ b₂ p₁ p₂ := ⟨by rw [← hΦ_proj, ← Category.assoc, hΦ_b]⟩
  let Ψ : E₂ ⟶ E₁ := hsqΨ.lift
  have hΨ_b : b₂ ≫ Ψ = b₁ := hsqΨ.fac_left
  have hΨ_proj : Ψ ≫ p₁ = p₂ := hsqΨ.fac_right
  obtain ⟨H₁, hH₁_0, hH₁_1, hH₁_proj⟩ :=
    exists_fiberwise_homotopy_to_id_of_leftAnodyne (p := p₁) hb₁
      (g := Φ ≫ Ψ) (by rw [Category.assoc, hΨ_proj, hΦ_proj])
      (by rw [← Category.assoc, hΦ_b, hΨ_b])
  obtain ⟨H₂, hH₂_0, hH₂_1, hH₂_proj⟩ :=
    exists_fiberwise_homotopy_to_id_of_leftAnodyne (p := p₂) hb₂
      (g := Ψ ≫ Φ) (by rw [Category.assoc, hΦ_proj, hΨ_proj])
      (by rw [← Category.assoc, hΨ_b, hΦ_b])
  constructor
  · let E₁Q : SSet.QCat.{u} := ⟨E₁, inferInstance⟩
    let E₂Q : SSet.QCat.{u} := ⟨E₂, inferInstance⟩
    let ΦQ : E₁Q ⟶ E₂Q := ObjectProperty.homMk Φ
    let ΨQ : E₂Q ⟶ E₁Q := ObjectProperty.homMk Ψ
    let : Category (E₁Q ⟶ E₁Q) := SSet.QCat.bicategory.homCategory E₁Q E₁Q
    let : Category (E₂Q ⟶ E₂Q) := SSet.QCat.bicategory.homCategory E₂Q E₂Q
    let hunit : 𝟙 E₁Q ≅ ΦQ ≫ ΨQ :=
      (twoIsoOfFiberwiseHomotopyLeftFibration p₁ p₁ (f := ΦQ ≫ ΨQ) (g := 𝟙 E₁Q)
        H₁ hH₁_0 hH₁_1 hH₁_proj).symm
    let hcounit : ΨQ ≫ ΦQ ≅ 𝟙 E₂Q :=
      twoIsoOfFiberwiseHomotopyLeftFibration p₂ p₂ (f := ΨQ ≫ ΦQ) (g := 𝟙 E₂Q)
        H₂ hH₂_0 hH₂_1 hH₂_proj
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit hunit hcounit, rfl⟩
  · intro b
    let : LeftFibration (pullback.snd p₁ (endpointVertex B.obj b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback p₁ (endpointVertex B.obj b)).flip
    let : LeftFibration (pullback.snd p₂ (endpointVertex B.obj b)) :=
      leftFibration_of_isPullback (IsPullback.of_hasPullback p₂ (endpointVertex B.obj b)).flip
    let : SSet.Quasicategory (pullback p₁ (endpointVertex B.obj b)) :=
      quasicategory_of_leftFibration (pullback.snd p₁ (endpointVertex B.obj b))
    let : SSet.Quasicategory (pullback p₂ (endpointVertex B.obj b)) :=
      quasicategory_of_leftFibration (pullback.snd p₂ (endpointVertex B.obj b))
    let F₁Q : SSet.QCat.{u} := ⟨pullback p₁ (endpointVertex B.obj b), inferInstance⟩
    let F₂Q : SSet.QCat.{u} := ⟨pullback p₂ (endpointVertex B.obj b), inferInstance⟩
    let q₁ : F₁Q.obj ⟶ (Δ[0] : SSet.{u}) := pullback.snd p₁ (endpointVertex B.obj b)
    let q₂ : F₂Q.obj ⟶ (Δ[0] : SSet.{u}) := pullback.snd p₂ (endpointVertex B.obj b)
    let Φb : F₁Q.obj ⟶ F₂Q.obj :=
      pullback.lift (pullback.fst p₁ (endpointVertex B.obj b) ≫ Φ) q₁
        (by rw [Category.assoc, hΦ_proj, pullback.condition])
    let Ψb : F₂Q.obj ⟶ F₁Q.obj :=
      pullback.lift (pullback.fst p₂ (endpointVertex B.obj b) ≫ Ψ) q₂
        (by rw [Category.assoc, hΨ_proj, pullback.condition])
    let H₁b : (Δ[1] : SSet.{u}) ⊗ F₁Q.obj ⟶ F₁Q.obj :=
      pullback.lift
        (((Δ[1] : SSet.{u}) ◁ pullback.fst p₁ (endpointVertex B.obj b)) ≫ H₁)
        (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) F₁Q.obj ≫ q₁)
        (by
          rw [Category.assoc, hH₁_proj, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
            Category.assoc, pullback.condition])
    let H₂b : (Δ[1] : SSet.{u}) ⊗ F₂Q.obj ⟶ F₂Q.obj :=
      pullback.lift
        (((Δ[1] : SSet.{u}) ◁ pullback.fst p₂ (endpointVertex B.obj b)) ≫ H₂)
        (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u}) F₂Q.obj ≫ q₂)
        (by
          rw [Category.assoc, hH₂_proj, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
            Category.assoc, pullback.condition])
    let ΦbQ : F₁Q ⟶ F₂Q := ObjectProperty.homMk Φb
    let ΨbQ : F₂Q ⟶ F₁Q := ObjectProperty.homMk Ψb
    let : Category (F₁Q ⟶ F₁Q) := SSet.QCat.bicategory.homCategory F₁Q F₁Q
    let : Category (F₂Q ⟶ F₂Q) := SSet.QCat.bicategory.homCategory F₂Q F₂Q
    let D0Q : SSet.QCat.{u} := ⟨(Δ[0] : SSet.{u}), inferInstance⟩
    let hunit : 𝟙 F₁Q ≅ ΦbQ ≫ ΨbQ :=
      (twoIsoOfFiberwiseHomotopyLeftFibration (B := D0Q) q₁ q₁
        (f := ΦbQ ≫ ΨbQ) (g := 𝟙 F₁Q) H₁b
        (by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
            have hwhisk : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 F₁Q.obj) ≫
                ((Δ[1] : SSet.{u}) ◁ pullback.fst p₁ (endpointVertex B.obj b)) =
                pullback.fst p₁ (endpointVertex B.obj b) ≫
                  CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₁) := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
                  CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
                ext U s; rfl
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
                  CartesianMonoidalCategory.lift_snd, Category.comp_id]
            rw [hwhisk, Category.assoc, hH₁_0]
            change pullback.fst p₁ (endpointVertex B.obj b) ≫ Φ ≫ Ψ =
              (Φb ≫ Ψb) ≫ pullback.fst p₁ (endpointVertex B.obj b)
            dsimp only [Φb, Ψb]
            rw [Category.assoc, pullback.lift_fst, ← Category.assoc (pullback.lift _ _ _),
              pullback.lift_fst, Category.assoc]
          · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
        (by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
            have hwhisk : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 F₁Q.obj) ≫
                ((Δ[1] : SSet.{u}) ◁ pullback.fst p₁ (endpointVertex B.obj b)) =
                pullback.fst p₁ (endpointVertex B.obj b) ≫
                  CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₁) := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
                  CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
                ext U s; rfl
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
                  CartesianMonoidalCategory.lift_snd, Category.comp_id]
            rw [hwhisk, Category.assoc, hH₁_1, Category.comp_id]
            exact (Category.id_comp _).symm
          · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
        (pullback.lift_snd _ _ _)).symm
    let hcounit : ΨbQ ≫ ΦbQ ≅ 𝟙 F₂Q :=
      twoIsoOfFiberwiseHomotopyLeftFibration (B := D0Q) q₂ q₂
        (f := ΨbQ ≫ ΦbQ) (g := 𝟙 F₂Q) H₂b
        (by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
            have hwhisk : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 F₂Q.obj) ≫
                ((Δ[1] : SSet.{u}) ◁ pullback.fst p₂ (endpointVertex B.obj b)) =
                pullback.fst p₂ (endpointVertex B.obj b) ≫
                  CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex0) (𝟙 E₂) := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
                  CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
                ext U s; rfl
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
                  CartesianMonoidalCategory.lift_snd, Category.comp_id]
            rw [hwhisk, Category.assoc, hH₂_0]
            change pullback.fst p₂ (endpointVertex B.obj b) ≫ Ψ ≫ Φ =
              (Ψb ≫ Φb) ≫ pullback.fst p₂ (endpointVertex B.obj b)
            dsimp only [Φb, Ψb]
            rw [Category.assoc, pullback.lift_fst, ← Category.assoc (pullback.lift _ _ _),
              pullback.lift_fst, Category.assoc]
          · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
        (by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
            have hwhisk : CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 F₂Q.obj) ≫
                ((Δ[1] : SSet.{u}) ◁ pullback.fst p₂ (endpointVertex B.obj b)) =
                pullback.fst p₂ (endpointVertex B.obj b) ≫
                  CartesianMonoidalCategory.lift (SSet.const stdSimplex1Vertex1) (𝟙 E₂) := by
              apply CartesianMonoidalCategory.hom_ext
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
                  CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
                ext U s; rfl
              · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
                  CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp,
                  CartesianMonoidalCategory.lift_snd, Category.comp_id]
            rw [hwhisk, Category.assoc, hH₂_1, Category.comp_id]
            exact (Category.id_comp _).symm
          · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm)
        (pullback.lift_snd _ _ _)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit hunit hcounit, rfl⟩

/-- **Main Theorem 2 (Closes Gap 2 of `MetrizableDGUnderSliceFibrantReplacement`)**:
For any map `ell : A.obj ⟶ L.obj` between quasicategories, vertex `K : A.obj _⦋0⦌`,
left fibration `p : E ⟶ L.obj`, left-anodyne map `j : edgeSourceFiber A.obj K ⟶ E`, and
comparison map `Φ : E ⟶ edgeSourceFiber L.obj (ell K)` over `L.obj` with
`j ≫ Φ = edgeSourceFiberMap ell K`:
1. `Φ` is a bicategorical equivalence `E ⟶ edgeSourceFiber L.obj (ell K)`, AND
2. for every vertex `b : L.obj _⦋0⦌`, the induced map on fibers over `b` is a bicategorical
   equivalence. -/
theorem underSliceLeftFibrantReplacement_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A.obj ⟶ L.obj) (K : A.obj _⦋0⦌)
    {E : SSet.{u}} (p : E ⟶ L.obj) [LeftFibration p]
    (j : edgeSourceFiber A.obj K ⟶ E) (hj : leftAnodyneExtensions j)
    (Φ : E ⟶ edgeSourceFiber L.obj (ell.app (op ⦋0⦌) K))
    (hΦ_proj : Φ ≫ edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K) = p)
    (hjΦ : j ≫ Φ = edgeSourceFiberMap ell K) :
    letI : SSet.Quasicategory L.obj := L.property
    letI : SSet.Quasicategory E := quasicategory_of_leftFibration p
    letI : SSet.Quasicategory (edgeSourceFiber L.obj (ell.app (op ⦋0⦌) K)) :=
      quasicategory_of_leftFibration (edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K))
    IsBicategoricalEquivalence
        (ObjectProperty.homMk Φ :
          (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨edgeSourceFiber L.obj (ell.app (op ⦋0⦌) K), inferInstance⟩) ∧
      ∀ b : L.obj _⦋0⦌,
        letI : LeftFibration (pullback.snd p (endpointVertex L.obj b)) :=
          leftFibration_of_isPullback (IsPullback.of_hasPullback p (endpointVertex L.obj b)).flip
        letI : LeftFibration (pullback.snd
            (edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K)) (endpointVertex L.obj b)) :=
          leftFibration_of_isPullback
            (IsPullback.of_hasPullback (edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K))
              (endpointVertex L.obj b)).flip
        letI : SSet.Quasicategory (pullback p (endpointVertex L.obj b)) :=
          quasicategory_of_leftFibration (pullback.snd p (endpointVertex L.obj b))
        letI : SSet.Quasicategory
            (pullback (edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K))
              (endpointVertex L.obj b)) :=
          quasicategory_of_leftFibration
            (pullback.snd (edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K))
              (endpointVertex L.obj b))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift (pullback.fst p (endpointVertex L.obj b) ≫ Φ)
              (pullback.snd p (endpointVertex L.obj b))
              (by rw [Category.assoc, hΦ_proj, pullback.condition])) :
            (⟨pullback p (endpointVertex L.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨pullback (edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K))
                (endpointVertex L.obj b), inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have hb₁ : leftAnodyneExtensions (edgeSourceFiberBasepointHom A.obj K ≫ j) :=
    MorphismProperty.comp_mem leftAnodyneExtensions _ _
      (edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions A.obj K) hj
  have hb₂ : leftAnodyneExtensions (edgeSourceFiberBasepointHom L.obj (ell.app (op ⦋0⦌) K)) :=
    edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions L.obj (ell.app (op ⦋0⦌) K)
  have hcomp : (edgeSourceFiberBasepointHom A.obj K ≫ j) ≫ Φ =
      edgeSourceFiberBasepointHom L.obj (ell.app (op ⦋0⦌) K) := by
    rw [Category.assoc, hjΦ, edgeSourceFiberBasepointHom_comp_map]
  exact isBicategoricalEquivalence_and_fiberwise_of_leftFibration_leftAnodyne
    p (edgeSourceFiberTarget L.obj (ell.app (op ⦋0⦌) K)) Φ hΦ_proj
    (edgeSourceFiberBasepointHom A.obj K ≫ j) hb₁
    (edgeSourceFiberBasepointHom L.obj (ell.app (op ⦋0⦌) K)) hb₂ hcomp

end LeftFibrationEquivalenceFromLeftAnodyne

/-! ## Section 3: Dual Over-Slice Right-Anodyne Basepoint & Dual Equivalences -/

section OverSliceBasepointRightAnodyne

/-- The class of right anodyne extensions: maps with the left lifting property against all
`rightFibrations`. -/
abbrev rightAnodyneExtensions : MorphismProperty SSet.{u} :=
  rightFibrations.{u}.llp

/-- Every right anodyne extension has the left lifting property against every `RightFibration`. -/
lemma rightAnodyneExtensions_hasLiftingProperty {A B X Y : SSet.{u}} {i : A ⟶ B}
    (hi : rightAnodyneExtensions i) (p : X ⟶ Y) [RightFibration p] :
    HasLiftingProperty i p :=
  hi _ RightFibration.mem

/-- **Exact Simplicial-Opposite Duality**: a morphism `i` in `SSet` is right anodyne if and only
if `SSet.opFunctor.map i` is left anodyne. -/
theorem rightAnodyneExtensions_iff_leftAnodyneExtensions_op {A B : SSet.{u}} (i : A ⟶ B) :
    rightAnodyneExtensions i ↔ leftAnodyneExtensions (SSet.opFunctor.{u}.map i) := by
  constructor
  · intro hi X Y p hp
    have : LeftFibration p := ⟨hp⟩
    have hR : RightFibration (SSet.opFunctor.{u}.map p) := by
      rw [rightFibration_iff_leftFibration_op]
      have : LeftFibration p := ⟨hp⟩
      let e : Arrow.mk (SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map p)) ≅ Arrow.mk p :=
        Arrow.isoMk
          (opFunctorSelfEquivalence.{u}.unitIso.symm.app X)
          (opFunctorSelfEquivalence.{u}.unitIso.symm.app Y)
          ((opFunctorSelfEquivalence.{u}.unitIso.inv.naturality p).symm)
      exact ⟨(leftFibrations.{u}.arrow_mk_iso_iff e).mpr LeftFibration.mem⟩
    have : RightFibration (SSet.opFunctor.{u}.map p) := hR
    have : HasLiftingProperty i (SSet.opFunctor.{u}.map p) :=
      rightAnodyneExtensions_hasLiftingProperty hi (SSet.opFunctor.{u}.map p)
    refine ⟨fun {f g} sq ↦ ?_⟩
    let ηH : ∀ Z : SSet.{u}, Z ⟶ SSet.opFunctor.{u}.obj (SSet.opFunctor.{u}.obj Z) :=
      fun Z ↦ opFunctorSelfEquivalence.{u}.unitIso.hom.app Z
    let ηI : ∀ Z : SSet.{u}, SSet.opFunctor.{u}.obj (SSet.opFunctor.{u}.obj Z) ⟶ Z :=
      fun Z ↦ opFunctorSelfEquivalence.{u}.unitIso.inv.app Z
    have hηH_nat : ∀ {Z W : SSet.{u}} (u : Z ⟶ W),
        u ≫ ηH W = ηH Z ≫ SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map u) :=
      fun u ↦ opFunctorSelfEquivalence.{u}.unitIso.hom.naturality u
    have hηI_nat : ∀ {Z W : SSet.{u}} (u : Z ⟶ W),
        SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map u) ≫ ηI W = ηI Z ≫ u :=
      fun u ↦ opFunctorSelfEquivalence.{u}.unitIso.inv.naturality u
    have htri : ∀ Z : SSet.{u},
        SSet.opFunctor.{u}.map (ηH Z) ≫ ηI (SSet.opFunctor.{u}.obj Z) =
          𝟙 (SSet.opFunctor.{u}.obj Z) :=
      fun Z ↦ by ext U s; rfl
    have hsqOp : CommSq
        (ηH A ≫ SSet.opFunctor.{u}.map f)
        i
        (SSet.opFunctor.{u}.map p)
        (ηH B ≫ SSet.opFunctor.{u}.map g) :=
      ⟨by
        rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp,
          ← Category.assoc, ← hηH_nat i, Category.assoc]⟩
    let l := hsqOp.lift
    refine ⟨⟨{
      l := SSet.opFunctor.{u}.map l ≫ ηI X
      fac_left := by
        rw [← Category.assoc, ← Functor.map_comp, hsqOp.fac_left, Functor.map_comp,
          Category.assoc, hηI_nat f, ← Category.assoc, htri A, Category.id_comp]
      fac_right := by
        rw [Category.assoc, ← hηI_nat p, ← Category.assoc, ← Functor.map_comp, hsqOp.fac_right,
          Functor.map_comp, Category.assoc, hηI_nat g, ← Category.assoc, htri B,
          Category.id_comp] }⟩⟩
  · intro hi X Y p hp
    have : RightFibration p := ⟨hp⟩
    have : LeftFibration (SSet.opFunctor.{u}.map p) :=
      (rightFibration_iff_leftFibration_op p).mp inferInstance
    have : HasLiftingProperty (SSet.opFunctor.{u}.map i) (SSet.opFunctor.{u}.map p) :=
      leftAnodyneExtensions_hasLiftingProperty hi
    refine ⟨fun {f g} sq ↦ ?_⟩
    let ηH : ∀ Z : SSet.{u}, Z ⟶ SSet.opFunctor.{u}.obj (SSet.opFunctor.{u}.obj Z) :=
      fun Z ↦ opFunctorSelfEquivalence.{u}.unitIso.hom.app Z
    let ηI : ∀ Z : SSet.{u}, SSet.opFunctor.{u}.obj (SSet.opFunctor.{u}.obj Z) ⟶ Z :=
      fun Z ↦ opFunctorSelfEquivalence.{u}.unitIso.inv.app Z
    have hηH_nat : ∀ {Z W : SSet.{u}} (u : Z ⟶ W),
        u ≫ ηH W = ηH Z ≫ SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map u) :=
      fun u ↦ opFunctorSelfEquivalence.{u}.unitIso.hom.naturality u
    have hηI_nat : ∀ {Z W : SSet.{u}} (u : Z ⟶ W),
        SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map u) ≫ ηI W = ηI Z ≫ u :=
      fun u ↦ opFunctorSelfEquivalence.{u}.unitIso.inv.naturality u
    have hηHI : ∀ Z : SSet.{u}, ηH Z ≫ ηI Z = 𝟙 Z :=
      fun Z ↦ opFunctorSelfEquivalence.{u}.unitIso.hom_inv_id_app Z
    have hsqOp : CommSq (SSet.opFunctor.{u}.map f) (SSet.opFunctor.{u}.map i)
        (SSet.opFunctor.{u}.map p) (SSet.opFunctor.{u}.map g) :=
      ⟨by rw [← Functor.map_comp, sq.w, Functor.map_comp]⟩
    let l := hsqOp.lift
    refine ⟨⟨{
      l := ηH B ≫ SSet.opFunctor.{u}.map l ≫ ηI X
      fac_left := by
        rw [← Category.assoc, hηH_nat i, Category.assoc, ← Category.assoc (SSet.opFunctor.{u}.map _),
          ← Functor.map_comp, hsqOp.fac_left, hηI_nat f, ← Category.assoc, hηHI A,
          Category.id_comp]
      fac_right := by
        rw [Category.assoc, Category.assoc, ← hηI_nat p,
          ← Category.assoc (SSet.opFunctor.{u}.map l), ← Functor.map_comp,
          hsqOp.fac_right, hηI_nat g, ← Category.assoc, hηHI B, Category.id_comp] }⟩⟩

/-- Canonical isomorphism `Δ[0] ≅ SSet.opFunctor.obj Δ[0]`. -/
def deltaZeroOpIso : (Δ[0] : SSet.{u}) ≅ SSet.opFunctor.{u}.obj (Δ[0] : SSet.{u}) where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun _ ↦
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const U.unop ⦋0⦌ 0) :
          (SSet.opFunctor.{u}.obj (Δ[0] : SSet.{u})).obj U)
      naturality := fun _ _ _ ↦ by
        ext _; apply SSet.stdSimplex.ext; intro i; exact Fin.ext (by omega) }
  inv := toDeltaZero (SSet.opFunctor.{u}.obj (Δ[0] : SSet.{u}))
  hom_inv_id := by
    exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
  inv_hom_id := by
    ext U s; apply SSet.stdSimplex.ext; intro i; exact Fin.ext (by omega)

/-- The canonical basepoint inclusion `Δ[0] ⟶ overSliceObj Q x` selecting the identity edge
over `x`. -/
def overSliceBasepointHom (Q : SSet.{u}) (x : Q _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ overSliceObj Q x :=
  deltaZeroOpIso.{u}.hom ≫
    SSet.opFunctor.{u}.map
      (edgeSourceFiberBasepointHom (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x))

/-- **Main Theorem 3 (Dual Over-Slice Basepoint is Right Anodyne)**:
For any simplicial set `Q` and vertex `x : Q _⦋0⦌`, `overSliceBasepointHom Q x` belongs to
`rightAnodyneExtensions`. -/
theorem overSliceBasepointHom_mem_rightAnodyneExtensions
    (Q : SSet.{u}) (x : Q _⦋0⦌) :
    rightAnodyneExtensions (overSliceBasepointHom Q x) := by
  rw [rightAnodyneExtensions_iff_leftAnodyneExtensions_op]
  dsimp only [overSliceBasepointHom]
  rw [Functor.map_comp]
  have hL : leftAnodyneExtensions
      (edgeSourceFiberBasepointHom (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x)) :=
    edgeSourceFiberBasepointHom_mem_leftAnodyneExtensions
      (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x)
  have hOp2 : leftAnodyneExtensions
      (SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map
        (edgeSourceFiberBasepointHom (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x)))) := by
    let e : Arrow.mk (SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map
        (edgeSourceFiberBasepointHom (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x)))) ≅
        Arrow.mk (edgeSourceFiberBasepointHom (SSet.opFunctor.{u}.obj Q)
          (SSet.opObjEquiv.symm x)) :=
      Arrow.isoMk
        (opFunctorSelfEquivalence.{u}.unitIso.symm.app _)
        (opFunctorSelfEquivalence.{u}.unitIso.symm.app _)
        ((opFunctorSelfEquivalence.{u}.unitIso.inv.naturality _).symm)
    exact (leftAnodyneExtensions.{u}.arrow_mk_iso_iff e).mpr hL
  exact MorphismProperty.comp_mem leftAnodyneExtensions _ _
    (MorphismProperty.of_isIso leftAnodyneExtensions _) hOp2

/-- `overSliceBasepointHom Q x : Δ[0] ⟶ overSliceObj Q x` has the left lifting property
against every `RightFibration`. -/
theorem overSliceBasepointHom_hasLiftingProperty
    (Q : SSet.{u}) (x : Q _⦋0⦌) {E B : SSet.{u}} (p : E ⟶ B) [RightFibration p] :
    HasLiftingProperty (overSliceBasepointHom Q x) p :=
  rightAnodyneExtensions_hasLiftingProperty
    (overSliceBasepointHom_mem_rightAnodyneExtensions Q x) p

/-- `UnderSliceLocalization.overSliceMap ell x` preserves the canonical basepoint inclusion. -/
lemma overSliceBasepointHom_comp_map {A L : SSet.{u}} (ell : A ⟶ L) (x : A _⦋0⦌) :
    overSliceBasepointHom A x ≫ UnderSliceLocalization.overSliceMap ell x =
      overSliceBasepointHom L (ell.app (op ⦋0⦌) x) := by
  dsimp only [overSliceBasepointHom, UnderSliceLocalization.overSliceMap]
  rw [Category.assoc, ← Functor.map_comp, ← Category.assoc]
  have hbase := edgeSourceFiberBasepointHom_comp_map (SSet.opFunctor.{u}.map ell)
    (SSet.opObjEquiv.symm x)
  change deltaZeroOpIso.{u}.hom ≫
      SSet.opFunctor.{u}.map
        ((edgeSourceFiberBasepointHom (SSet.opFunctor.{u}.obj A) (SSet.opObjEquiv.symm x) ≫
          edgeSourceFiberMap (SSet.opFunctor.{u}.map ell) (SSet.opObjEquiv.symm x)) ≫
          (eqToIso _).hom) = _
  rw [hbase]
  rfl

/-- Helper: `overSliceEdgeSourceProjection Q x` is a `RightFibration` when `Q` is a
quasicategory. -/
lemma rightFibration_overSliceEdgeSourceProjection (Q : SSet.{u}) [SSet.Quasicategory Q]
    (x : Q _⦋0⦌) :
    RightFibration (overSliceEdgeSourceProjection Q x) := by
  rw [rightFibration_iff_leftFibration_op]
  have hcomp : SSet.opFunctor.{u}.map (overSliceEdgeSourceProjection Q x) =
      SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map
        (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x))) ≫
      SSet.opFunctor.{u}.map (opFunctorSelfEquivalence.{u}.unitIso.inv.app Q) := by
    dsimp only [overSliceEdgeSourceProjection]
    exact Functor.map_comp SSet.opFunctor.{u} _ _
  rw [hcomp]
  have : LeftFibration (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj Q)
      (SSet.opObjEquiv.symm x)) := inferInstance
  let e : Arrow.mk (SSet.opFunctor.{u}.map (SSet.opFunctor.{u}.map
      (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x))) ≫
      SSet.opFunctor.{u}.map (opFunctorSelfEquivalence.{u}.unitIso.inv.app Q)) ≅
      Arrow.mk (edgeSourceFiberTarget (SSet.opFunctor.{u}.obj Q) (SSet.opObjEquiv.symm x)) :=
    Arrow.isoMk
      (opFunctorSelfEquivalence.{u}.unitIso.symm.app _)
      (Iso.refl _)
      (by
        simp only [Iso.refl_hom, Category.comp_id]
        exact (opFunctorSelfEquivalence.{u}.unitIso.inv.naturality _).symm)
  exact ⟨(leftFibrations.{u}.arrow_mk_iso_iff e).mpr LeftFibration.mem⟩

/-- Helper: any isomorphism `X ≅ Y` in `SSet.QCat` induces a `Bicategory.Equivalence X Y`
whose `hom` is `e.hom`. -/
private noncomputable def bicategoryEquivalenceOfQCatIso {X Y : SSet.QCat.{u}} (e : X ≅ Y) :
    Bicategory.Equivalence X Y := by
  letI : Category (X ⟶ X) := SSet.QCat.bicategory.homCategory X X
  letI : Category (Y ⟶ Y) := SSet.QCat.bicategory.homCategory Y Y
  exact Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso e.hom_inv_id.symm) (eqToIso e.inv_hom_id)

/-- **Dual Total-Space & Fiberwise Equivalence Theorem for Right-Fibrant Replacements**:
For any map `ell : A.obj ⟶ L.obj` between quasicategories, vertex `K : A.obj _⦋0⦌`,
right fibration `p : E ⟶ L.obj`, right-anodyne map `j : overSliceObj A.obj K ⟶ E`, and
comparison map `Φ : E ⟶ overSliceObj L.obj (ell K)` over `L.obj` with
`j ≫ Φ = overSliceMap ell K`:
1. `Φ` is a bicategorical equivalence `E ⟶ overSliceObj L.obj (ell K)`, AND
2. for every vertex `b : L.obj _⦋0⦌`, the induced map on fibers over `b` is a bicategorical
   equivalence. -/
theorem overSliceRightFibrantReplacement_isBicategoricalEquivalence
    {A L : SSet.QCat.{u}} (ell : A.obj ⟶ L.obj) (K : A.obj _⦋0⦌)
    {E : SSet.{u}} (p : E ⟶ L.obj) [RightFibration p]
    (j : overSliceObj A.obj K ⟶ E) (hj : rightAnodyneExtensions j)
    (Φ : E ⟶ overSliceObj L.obj (ell.app (op ⦋0⦌) K))
    (hΦ_proj : Φ ≫ overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K) = p)
    (hjΦ : j ≫ Φ = UnderSliceLocalization.overSliceMap ell K) :
    letI : SSet.Quasicategory L.obj := L.property
    letI : RightFibration (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K)) :=
      rightFibration_overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K)
    letI : SSet.Quasicategory E := quasicategory_of_rightFibration p
    letI : SSet.Quasicategory (overSliceObj L.obj (ell.app (op ⦋0⦌) K)) :=
      quasicategory_of_rightFibration (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
    IsBicategoricalEquivalence
        (ObjectProperty.homMk Φ :
          (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨overSliceObj L.obj (ell.app (op ⦋0⦌) K), inferInstance⟩) ∧
      ∀ b : L.obj _⦋0⦌,
        letI : RightFibration (pullback.snd p (endpointVertex L.obj b)) :=
          rightFibration_of_isPullback (IsPullback.of_hasPullback p (endpointVertex L.obj b)).flip
        letI : RightFibration (pullback.snd
            (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
            (endpointVertex L.obj b)) :=
          rightFibration_of_isPullback
            (IsPullback.of_hasPullback
              (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
              (endpointVertex L.obj b)).flip
        letI : SSet.Quasicategory (pullback p (endpointVertex L.obj b)) :=
          quasicategory_of_rightFibration (pullback.snd p (endpointVertex L.obj b))
        letI : SSet.Quasicategory
            (pullback (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
              (endpointVertex L.obj b)) :=
          quasicategory_of_rightFibration
            (pullback.snd (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
              (endpointVertex L.obj b))
        IsBicategoricalEquivalence
          (ObjectProperty.homMk
            (pullback.lift (pullback.fst p (endpointVertex L.obj b) ≫ Φ)
              (pullback.snd p (endpointVertex L.obj b))
              (by rw [Category.assoc, hΦ_proj, pullback.condition])) :
            (⟨pullback p (endpointVertex L.obj b), inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨pullback
                (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
                (endpointVertex L.obj b), inferInstance⟩) := by
  have : SSet.Quasicategory L.obj := L.property
  have hRF_over :
      RightFibration (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K)) :=
    rightFibration_overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K)
  let : SSet.Quasicategory E := quasicategory_of_rightFibration p
  let : SSet.Quasicategory (overSliceObj L.obj (ell.app (op ⦋0⦌) K)) :=
    quasicategory_of_rightFibration (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
  have hLF_p : LeftFibration (SSet.opFunctor.{u}.map p) :=
    (rightFibration_iff_leftFibration_op p).mp inferInstance
  have hLF_over : LeftFibration
      (SSet.opFunctor.{u}.map (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))) :=
    (rightFibration_iff_leftFibration_op _).mp hRF_over
  have hb₁R : rightAnodyneExtensions (overSliceBasepointHom A.obj K ≫ j) :=
    MorphismProperty.comp_mem rightAnodyneExtensions _ _
      (overSliceBasepointHom_mem_rightAnodyneExtensions A.obj K) hj
  have hb₂R : rightAnodyneExtensions (overSliceBasepointHom L.obj (ell.app (op ⦋0⦌) K)) :=
    overSliceBasepointHom_mem_rightAnodyneExtensions L.obj (ell.app (op ⦋0⦌) K)
  have hb₁L : leftAnodyneExtensions
      (SSet.opFunctor.{u}.map (overSliceBasepointHom A.obj K ≫ j)) :=
    (rightAnodyneExtensions_iff_leftAnodyneExtensions_op _).mp hb₁R
  have hb₂L : leftAnodyneExtensions
      (SSet.opFunctor.{u}.map (overSliceBasepointHom L.obj (ell.app (op ⦋0⦌) K))) :=
    (rightAnodyneExtensions_iff_leftAnodyneExtensions_op _).mp hb₂R
  have hΦop_proj : SSet.opFunctor.{u}.map Φ ≫
      SSet.opFunctor.{u}.map (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K)) =
      SSet.opFunctor.{u}.map p := by
    rw [← Functor.map_comp, hΦ_proj]
  have hΦop_b : SSet.opFunctor.{u}.map (overSliceBasepointHom A.obj K ≫ j) ≫
      SSet.opFunctor.{u}.map Φ =
      SSet.opFunctor.{u}.map (overSliceBasepointHom L.obj (ell.app (op ⦋0⦌) K)) := by
    rw [← Functor.map_comp, Category.assoc, hjΦ, overSliceBasepointHom_comp_map]
  obtain ⟨hTotOp, hFibOp⟩ :=
    @isBicategoricalEquivalence_and_fiberwise_of_leftFibration_leftAnodyne
      (opQCat L) _ _ _
      (SSet.opFunctor.{u}.map p)
      hLF_p
      (SSet.opFunctor.{u}.map (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K)))
      hLF_over
      (SSet.opFunctor.{u}.map Φ) hΦop_proj
      (SSet.opFunctor.{u}.map (overSliceBasepointHom A.obj K ≫ j)) hb₁L
      (SSet.opFunctor.{u}.map (overSliceBasepointHom L.obj (ell.app (op ⦋0⦌) K))) hb₂L
      hΦop_b
  constructor
  · have hTotOp2 : IsBicategoricalEquivalence
        (opQCatMap (ObjectProperty.homMk (SSet.opFunctor.{u}.map Φ) :
          opQCat (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶
            opQCat (⟨overSliceObj L.obj (ell.app (op ⦋0⦌) K), inferInstance⟩ : SSet.QCat.{u}))) :=
      isBicategoricalEquivalence_opQCatMap hTotOp
    let EQ : SSet.QCat.{u} := ⟨E, inferInstance⟩
    let OQ : SSet.QCat.{u} := ⟨overSliceObj L.obj (ell.app (op ⦋0⦌) K), inferInstance⟩
    let iso₁ : EQ ≅ opQCat (opQCat EQ) :=
      { hom := ObjectProperty.homMk (opFunctorSelfEquivalence.{u}.unitIso.hom.app E)
        inv := ObjectProperty.homMk (opFunctorSelfEquivalence.{u}.unitIso.inv.app E)
        hom_inv_id := by
          ext : 1; exact opFunctorSelfEquivalence.{u}.unitIso.hom_inv_id_app E
        inv_hom_id := by
          ext : 1; exact opFunctorSelfEquivalence.{u}.unitIso.inv_hom_id_app E }
    let iso₂ : opQCat (opQCat OQ) ≅ OQ :=
      { hom := ObjectProperty.homMk
          (opFunctorSelfEquivalence.{u}.unitIso.inv.app (overSliceObj L.obj (ell.app (op ⦋0⦌) K)))
        inv := ObjectProperty.homMk
          (opFunctorSelfEquivalence.{u}.unitIso.hom.app (overSliceObj L.obj (ell.app (op ⦋0⦌) K)))
        hom_inv_id := by
          ext : 1
          exact opFunctorSelfEquivalence.{u}.unitIso.inv_hom_id_app _
        inv_hom_id := by
          ext : 1
          exact opFunctorSelfEquivalence.{u}.unitIso.hom_inv_id_app _ }
    have hfac : (ObjectProperty.homMk Φ : EQ ⟶ OQ) =
        iso₁.hom ≫ opQCatMap (ObjectProperty.homMk (SSet.opFunctor.{u}.map Φ) :
          opQCat EQ ⟶ opQCat OQ) ≫ iso₂.hom := by
      ext : 1
      change Φ = opFunctorSelfEquivalence.{u}.unitIso.hom.app E ≫
        (opFunctorSelfEquivalence.{u}.functor ⋙ opFunctorSelfEquivalence.{u}.inverse).map Φ ≫
        opFunctorSelfEquivalence.{u}.unitIso.inv.app _
      rw [opFunctorSelfEquivalence.{u}.unitIso.inv.naturality,
        ← Category.assoc, opFunctorSelfEquivalence.{u}.unitIso.hom_inv_id_app, Category.id_comp]
      rfl
    rw [hfac]
    exact IsBicategoricalEquivalence.comp ⟨bicategoryEquivalenceOfQCatIso iso₁, rfl⟩
      (IsBicategoricalEquivalence.comp hTotOp2 ⟨bicategoryEquivalenceOfQCatIso iso₂, rfl⟩)
  · intro b
    let : RightFibration (pullback.snd p (endpointVertex L.obj b)) :=
      rightFibration_of_isPullback (IsPullback.of_hasPullback p (endpointVertex L.obj b)).flip
    let : RightFibration (pullback.snd
        (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
        (endpointVertex L.obj b)) :=
      rightFibration_of_isPullback
        (IsPullback.of_hasPullback
          (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
          (endpointVertex L.obj b)).flip
    let : SSet.Quasicategory (pullback p (endpointVertex L.obj b)) :=
      quasicategory_of_rightFibration (pullback.snd p (endpointVertex L.obj b))
    let : SSet.Quasicategory
        (pullback (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
          (endpointVertex L.obj b)) :=
      quasicategory_of_rightFibration
        (pullback.snd (overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K))
          (endpointVertex L.obj b))
    let bop : (SSet.opFunctor.{u}.obj L.obj) _⦋0⦌ := SSet.opObjEquiv.symm b
    let p_over := overSliceEdgeSourceProjection L.obj (ell.app (op ⦋0⦌) K)
    have hVertOp : deltaZeroOpIso.{u}.inv ≫ endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop =
        SSet.opFunctor.{u}.map (endpointVertex L.obj b) := by
      ext U s
      change (SSet.opFunctor.{u}.obj L.obj).map (SimplexCategory.const U.unop ⦋0⦌ 0).op bop =
        L.obj.map (SimplexCategory.const U.unop ⦋0⦌ 0).op b
      rfl
    let pbIsoDelta : ∀ {X : SSet.{u}} (q : X ⟶ SSet.opFunctor.{u}.obj L.obj),
        pullback q (deltaZeroOpIso.{u}.inv ≫ endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) ≅
          pullback q (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) := fun q ↦
      { hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ deltaZeroOpIso.{u}.inv)
          (by rw [Category.assoc, pullback.condition])
        inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ deltaZeroOpIso.{u}.hom)
          (by rw [Category.assoc, deltaZeroOpIso.{u}.hom_inv_id_assoc, pullback.condition])
        hom_inv_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
          · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc,
              deltaZeroOpIso.{u}.inv_hom_id, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
          · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm }
    let pb1Iso : SSet.opFunctor.{u}.obj (pullback p (endpointVertex L.obj b)) ≅
        pullback (SSet.opFunctor.{u}.map p) (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) :=
      (Limits.PreservesPullback.iso SSet.opFunctor.{u} p (endpointVertex L.obj b)) ≪≫
        pullback.congrHom rfl hVertOp.symm ≪≫
        pbIsoDelta (SSet.opFunctor.{u}.map p)
    let pb2Iso : SSet.opFunctor.{u}.obj (pullback p_over (endpointVertex L.obj b)) ≅
        pullback (SSet.opFunctor.{u}.map p_over)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) :=
      (Limits.PreservesPullback.iso SSet.opFunctor.{u} p_over (endpointVertex L.obj b)) ≪≫
        pullback.congrHom rfl hVertOp.symm ≪≫
        pbIsoDelta (SSet.opFunctor.{u}.map p_over)
    let : LeftFibration (pullback.snd (SSet.opFunctor.{u}.map p)
        (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop)) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback (SSet.opFunctor.{u}.map p)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop)).flip
    let : LeftFibration (pullback.snd (SSet.opFunctor.{u}.map p_over)
        (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop)) :=
      leftFibration_of_isPullback
        (IsPullback.of_hasPullback (SSet.opFunctor.{u}.map p_over)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop)).flip
    let : SSet.Quasicategory (pullback (SSet.opFunctor.{u}.map p)
        (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop)) :=
      quasicategory_of_leftFibration
        (pullback.snd (SSet.opFunctor.{u}.map p)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop))
    let : SSet.Quasicategory (pullback (SSet.opFunctor.{u}.map p_over)
        (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop)) :=
      quasicategory_of_leftFibration
        (pullback.snd (SSet.opFunctor.{u}.map p_over)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop))
    let Φb : pullback p (endpointVertex L.obj b) ⟶ pullback p_over (endpointVertex L.obj b) :=
      pullback.lift (pullback.fst p (endpointVertex L.obj b) ≫ Φ)
        (pullback.snd p (endpointVertex L.obj b))
        (by rw [Category.assoc, hΦ_proj, pullback.condition])
    let ΦbOp : pullback (SSet.opFunctor.{u}.map p)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) ⟶
        pullback (SSet.opFunctor.{u}.map p_over)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) :=
      pullback.lift
        (pullback.fst (SSet.opFunctor.{u}.map p)
            (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) ≫
          SSet.opFunctor.{u}.map Φ)
        (pullback.snd (SSet.opFunctor.{u}.map p)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop))
        (by rw [Category.assoc, hΦop_proj, pullback.condition])
    have hpb1_fst : pb1Iso.hom ≫
        pullback.fst (SSet.opFunctor.{u}.map p)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) =
        SSet.opFunctor.{u}.map (pullback.fst p (endpointVertex L.obj b)) := by
      dsimp only [pb1Iso, pbIsoDelta, Iso.trans_hom]
      rw [Category.assoc, Category.assoc, pullback.lift_fst]
      simp only [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
        Limits.PreservesPullback.iso_hom_fst]
    have hpb2_fst : pb2Iso.hom ≫
        pullback.fst (SSet.opFunctor.{u}.map p_over)
          (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) =
        SSet.opFunctor.{u}.map (pullback.fst p_over (endpointVertex L.obj b)) := by
      dsimp only [pb2Iso, pbIsoDelta, Iso.trans_hom]
      rw [Category.assoc, Category.assoc, pullback.lift_fst]
      simp only [pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
        Limits.PreservesPullback.iso_hom_fst]
    have hcomm : SSet.opFunctor.{u}.map Φb ≫ pb2Iso.hom = pb1Iso.hom ≫ ΦbOp := by
      apply pullback.hom_ext
      · rw [Category.assoc, hpb2_fst, ← Functor.map_comp]
        have h1 : Φb ≫ pullback.fst p_over (endpointVertex L.obj b) =
            pullback.fst p (endpointVertex L.obj b) ≫ Φ :=
          pullback.lift_fst _ _ _
        rw [h1, Functor.map_comp, ← hpb1_fst, Category.assoc, Category.assoc]
        congr 1
        have h2 : ΦbOp ≫ pullback.fst (SSet.opFunctor.{u}.map p_over)
            (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) =
            pullback.fst (SSet.opFunctor.{u}.map p)
              (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop) ≫
              SSet.opFunctor.{u}.map Φ :=
          pullback.lift_fst _ _ _
        exact h2.symm
      · exact (eq_toDeltaZero _).trans (eq_toDeltaZero _).symm
    let F₁Q : SSet.QCat.{u} := ⟨pullback p (endpointVertex L.obj b), inferInstance⟩
    let F₂Q : SSet.QCat.{u} := ⟨pullback p_over (endpointVertex L.obj b), inferInstance⟩
    let F₁OpQ : SSet.QCat.{u} :=
      ⟨pullback (SSet.opFunctor.{u}.map p)
        (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop), inferInstance⟩
    let F₂OpQ : SSet.QCat.{u} :=
      ⟨pullback (SSet.opFunctor.{u}.map p_over)
        (endpointVertex (SSet.opFunctor.{u}.obj L.obj) bop), inferInstance⟩
    have hFib_b : IsBicategoricalEquivalence (ObjectProperty.homMk ΦbOp : F₁OpQ ⟶ F₂OpQ) :=
      hFibOp bop
    let qIso1 : opQCat F₁Q ≅ F₁OpQ :=
      { hom := ObjectProperty.homMk pb1Iso.hom
        inv := ObjectProperty.homMk pb1Iso.inv
        hom_inv_id := by ext : 1; exact pb1Iso.hom_inv_id
        inv_hom_id := by ext : 1; exact pb1Iso.inv_hom_id }
    let qIso2 : F₂OpQ ≅ opQCat F₂Q :=
      { hom := ObjectProperty.homMk pb2Iso.inv
        inv := ObjectProperty.homMk pb2Iso.hom
        hom_inv_id := by ext : 1; exact pb2Iso.inv_hom_id
        inv_hom_id := by ext : 1; exact pb2Iso.hom_inv_id }
    have hOpEquiv : IsBicategoricalEquivalence
        (opQCatMap (ObjectProperty.homMk Φb : F₁Q ⟶ F₂Q)) := by
      have hfac : opQCatMap (ObjectProperty.homMk Φb : F₁Q ⟶ F₂Q) =
          qIso1.hom ≫ (ObjectProperty.homMk ΦbOp : F₁OpQ ⟶ F₂OpQ) ≫ qIso2.hom := by
        ext : 1
        change SSet.opFunctor.{u}.map Φb = pb1Iso.hom ≫ ΦbOp ≫ pb2Iso.inv
        rw [← Category.assoc, ← hcomm, Category.assoc, pb2Iso.hom_inv_id, Category.comp_id]
      rw [hfac]
      exact IsBicategoricalEquivalence.comp ⟨bicategoryEquivalenceOfQCatIso qIso1, rfl⟩
        (IsBicategoricalEquivalence.comp hFib_b ⟨bicategoryEquivalenceOfQCatIso qIso2, rfl⟩)
    have hOp2Equiv := isBicategoricalEquivalence_opQCatMap hOpEquiv
    let iso₁ : F₁Q ≅ opQCat (opQCat F₁Q) :=
      { hom := ObjectProperty.homMk (opFunctorSelfEquivalence.{u}.unitIso.hom.app _)
        inv := ObjectProperty.homMk (opFunctorSelfEquivalence.{u}.unitIso.inv.app _)
        hom_inv_id := by ext : 1; exact opFunctorSelfEquivalence.{u}.unitIso.hom_inv_id_app _
        inv_hom_id := by ext : 1; exact opFunctorSelfEquivalence.{u}.unitIso.inv_hom_id_app _ }
    let iso₂ : opQCat (opQCat F₂Q) ≅ F₂Q :=
      { hom := ObjectProperty.homMk (opFunctorSelfEquivalence.{u}.unitIso.inv.app _)
        inv := ObjectProperty.homMk (opFunctorSelfEquivalence.{u}.unitIso.hom.app _)
        hom_inv_id := by ext : 1; exact opFunctorSelfEquivalence.{u}.unitIso.inv_hom_id_app _
        inv_hom_id := by ext : 1; exact opFunctorSelfEquivalence.{u}.unitIso.hom_inv_id_app _ }
    have hfac : (ObjectProperty.homMk Φb : F₁Q ⟶ F₂Q) =
        iso₁.hom ≫ opQCatMap (opQCatMap (ObjectProperty.homMk Φb : F₁Q ⟶ F₂Q)) ≫ iso₂.hom := by
      ext : 1
      change Φb = opFunctorSelfEquivalence.{u}.unitIso.hom.app _ ≫
        (opFunctorSelfEquivalence.{u}.functor ⋙ opFunctorSelfEquivalence.{u}.inverse).map Φb ≫
        opFunctorSelfEquivalence.{u}.unitIso.inv.app _
      rw [opFunctorSelfEquivalence.{u}.unitIso.inv.naturality,
        ← Category.assoc, opFunctorSelfEquivalence.{u}.unitIso.hom_inv_id_app, Category.id_comp]
      rfl
    rw [hfac]
    exact IsBicategoricalEquivalence.comp ⟨bicategoryEquivalenceOfQCatIso iso₁, rfl⟩
      (IsBicategoricalEquivalence.comp hOp2Equiv ⟨bicategoryEquivalenceOfQCatIso iso₂, rfl⟩)

end OverSliceBasepointRightAnodyne

end LeanLCAExactChallenge.Infinity.UnderSliceBasepointAnodyne
