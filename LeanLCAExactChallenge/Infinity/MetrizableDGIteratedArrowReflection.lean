import LeanLCAExactChallenge.Infinity.MetrizableDGIteratedArrowLocalization

/-!
# Iterated Arrow Base-Change Marking Reflection (`hIterReflect`) from Left Roofs

This module establishes the general abstract reduction of `IterArrowVertexBaseChangeLeftEdgeFactorization`
(and hence the 2D iterated-arrow marking reflection obligation `hIterReflect` for `SquareShape = Δ[1] × Δ[1]`)
to the 1-step left-roof property `QCatLeftRoofProperty` on a quasicategory functor `ell : A ⟶ L`:

1. `QCatLeftRoofProperty ell`: every morphism `e : ell(x) ⟶ y` in `L` starting from the image of an
   object `x : A` admits a 1-step left roof `(f_A : x ⟶ z, w_L : y ≃ ell(z), csTop : e ∘ w_L ≃ ell(f_A))`.
2. `sourceBaseChangeVerticalEquiv_of_leftRoof`: proves `SourceBaseChangeVerticalEquiv ell` (every vertex
   of `arrowVertexBaseChangeQCat (δ 1) ell` admits a vertical equivalence to the image of
   `arrowVertexBaseChangeFirstMap (δ 1) ell`) from `QCatLeftRoofProperty ell` for any `A L : SSet.QCat.{u}`.
3. `iterArrowVertexBaseChange_leftEdgeFactorization_of_verticalEquiv`: proves
   `IterArrowVertexBaseChangeLeftEdgeFactorization (δ 1) W ell` from `SourceBaseChangeVerticalEquiv ell`
   for any `A L : SSet.QCat.{u}`, `W : EdgeMarking A.obj`, and `ell : A ⟶ L`.
4. Direct-DG wiring (`directDG_iteratedSourceBaseChangeFirstMap_reflectsMarking_of_arrowLeftRoof`,
   `directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical_and_arrowLeftRoof`,
   `directDG_mappingLocalization_squareShape_of_arrow_and_iteratedStrictVert_and_arrowLeftRoof`, and
   `directDGEquivalenceForcing_stableSquareCalculus_of_iteratedStrictVert_and_arrowLeftRoof`).
-/

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.Limits
open Simplicial Opposite
open scoped MonoidalCategory Simplicial

universe u

section AbstractLeftRoofToReflection

/-! ## Section 1: Private Simplicial Helpers -/

private lemma edgeIsEquivalence_of_edge_eq_ref
    {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y x' y' : Q _⦋0⦌} {e₁ : SSet.Edge x y} {e₂ : SSet.Edge x' y'}
    (h : EdgeIsEquivalence e₁) (heq : e₁.edge = e₂.edge) :
    EdgeIsEquivalence e₂ := by
  have hx : x = x' := by rw [← e₁.src_eq, ← e₂.src_eq, heq]
  have hy : y = y' := by rw [← e₁.tgt_eq, ← e₂.tgt_eq, heq]
  subst hx; subst hy
  have hEdge : e₁ = e₂ := by cases e₁; cases e₂; cases heq; rfl
  rwa [← hEdge]

private lemma edgeIsEquivalence_d1_of_d2_d0_ref {Q : SSet.{u}} [SSet.Quasicategory Q]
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
  have h0' : EdgeIsEquivalence e0 := edgeIsEquivalence_of_edge_eq_ref h0 rfl
  have h1' : EdgeIsEquivalence e1 := by
    unfold EdgeIsEquivalence at h2 h0' ⊢
    have hcomp_eq : edgeHomotopyClass e2 ≫ edgeHomotopyClass e0 = edgeHomotopyClass e1 :=
      SSet.Truncated.HomotopyCategory.homMk_comp_homMk hcomp.toTruncated
    rw [← hcomp_eq]
    exact inferInstance
  exact edgeIsEquivalence_of_edge_eq_ref h1' rfl

private lemma yonedaEquiv_delta_comp_ref {Q : SSet.{u}} {n : ℕ}
    (i : Fin (n + 2)) (f : (Δ[n + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) = Q.δ i (SSet.yonedaEquiv f) := by
  rw [SSet.yonedaEquiv_comp]
  change f.app (op ⦋n⦌) (Δ[n + 1].δ i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))) =
    Q.δ i (f.app (op ⦋n + 1⦌) (SSet.yonedaEquiv (𝟙 Δ[n + 1])))
  exact SSet.δ_naturality_apply f i (SSet.yonedaEquiv (𝟙 Δ[n + 1]))

private lemma edge_id_yonedaEquiv_ref {X : SSet.{u}} (x : X _⦋0⦌) :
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

private lemma hom_apply_eq_ref {α β : Type u} {f g : α ⟶ β} (h : f = g) (x : α) :
    f x = g x := congrArg (fun k ↦ k x) h

private lemma natTrans_delta_apply_ref {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    Y.δ i (f.app (op ⦋n + 1⦌) x) = f.app (op ⦋n⦌) (X.δ i x) :=
  (hom_apply_eq_ref (f.naturality (SimplexCategory.δ i).op) x).symm

private lemma ihom_stdSimplexZero_hom_ext_ref {K X : SSet.{u}}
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

private lemma internalHomPrecomp_delta1_comp_eval0_ref (X : SSet.{u}) :
    internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
  internalHomPrecomp_comp_evaluationAtVertex (Q := X)
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma internalHomPrecomp_id_comp_eval0_ref (X : SSet.{u}) :
    internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) X ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
  internalHomPrecomp_comp_evaluationAtVertex (Q := X) (𝟙 (Δ[0] : SSet.{u}))
    (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma ihom_map_comp_eval_ref {K X Y : SSet.{u}} (f : X ⟶ Y) (k : K _⦋0⦌) :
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

private lemma ihom_map_comp_eval0_ref {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[0] : SSet.{u})).map f ≫
      internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) Y
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
    internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) X
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ f :=
  ihom_map_comp_eval_ref f (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private lemma arrowVertexOfEdge_eval0_ref {X : SSet.{u}} (f : X _⦋1⦌) :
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
  rw [h, yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply]

private lemma arrowVertexOfEdge_injective_ref {Q : SSet.{u}} {e₁ e₂ : Q _⦋1⦌}
    (h : arrowVertexOfEdge e₁ = arrowVertexOfEdge e₂) : e₁ = e₂ := by
  unfold arrowVertexOfEdge at h
  have h1 := (SSet.unitHomEquiv _).injective h
  have h2 := congrArg MonoidalClosed.uncurry h1
  unfold MonoidalClosed.curry' at h2
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry] at h2
  exact SSet.yonedaEquiv.symm.injective ((cancel_epi (ρ_ (Δ[1] : SSet.{u})).hom).mp h2)

private lemma quasicategory_of_iso_ref {X Y : SSet.{u}} (e : X ≅ Y) [SSet.Quasicategory Y] :
    SSet.Quasicategory X :=
  { hornFilling' := fun _ _ f h0 hn ↦ by
      obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hn (f ≫ e.hom)
      exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg, Category.assoc, e.hom_inv_id, Category.comp_id]⟩ }

private lemma castEndpoints_edge_ref {X : SSet.{u}} {x₀ x₁ y₀ y₁ : X _⦋0⦌}
    (h₀ : y₀ = x₀) (h₁ : y₁ = x₁) (e : SSet.Edge x₀ x₁) :
    (SSet.Edge.castEndpoints h₀ h₁ e).edge = e.edge := by
  subst h₀; subst h₁; rfl

private lemma ihom_arrow_edgeIsEquivalence_of_eval0_eval1_ref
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
  let KQ : SSet.QCat.{u} := ⟨(Δ[1] : SSet.{u}), quasicategory_of_iso_ref (SSet.stdSimplex.isoNerve 1)⟩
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
        rw [castEndpoints_edge_ref]
        exact congrArg
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌))
          (castEndpoints_edge_ref hf hg (SSet.Edge.mk' e))
      exact edgeIsEquivalence_of_edge_eq_ref h0 hedge.symm
    · have hedge : (internalHomEdgeApp e' (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).edge =
          ((SSet.Edge.mk' e).map (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge := by
        unfold internalHomEdgeApp
        rw [castEndpoints_edge_ref]
        exact congrArg
          ((internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) Q.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌))
          (castEndpoints_edge_ref hf hg (SSet.Edge.mk' e))
      exact edgeIsEquivalence_of_edge_eq_ref h1 hedge.symm
  exact edgeIsEquivalence_of_edge_eq_ref he' (castEndpoints_edge_ref hf hg (SSet.Edge.mk' e))

private lemma arrowSquareMap_comp_ihom_map_ref {P Q : SSet.{u}} (F : P ⟶ Q)
    (σ₀ σ₁ : P _⦋2⦌) (hdiag : P.δ (1 : Fin 3) σ₀ = P.δ (1 : Fin 3) σ₁)
    (hdiag' : Q.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ₀) = Q.δ (1 : Fin 3) (F.app (op ⦋2⦌) σ₁)) :
    arrowSquareMap (F.app (op ⦋2⦌) σ₀) (F.app (op ⦋2⦌) σ₁) hdiag' =
      arrowSquareMap σ₀ σ₁ hdiag ≫ (ihom (Δ[1] : SSet.{u})).map F := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  exact (arrowSquareMap_map F σ₀ σ₁ hdiag).symm

private lemma pullback_horn21_lift_over_ref {X Y Z : SSet.{u}}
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
    rw [← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply,
      ← Category.assoc, SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply]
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
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_delta_comp_ref,
        Equiv.apply_symm_apply]
      exact hu
    · rw [← Category.assoc, SSet.horn₂₁.isPushout.inr_desc, Category.assoc, pullback.condition.symm,
        ← Category.assoc]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
      rw [← Category.assoc, ← Category.assoc, hι]
      congr 1
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_delta_comp_ref,
        Equiv.apply_symm_apply]
      exact hv
  have : HasLiftingProperty (SSet.horn.{u} 2 (1 : Fin 3)).ι pL :=
    SSet.InnerFibration.mem _
      (SSet.horn_ι_mem_innerHornInclusions (by decide) (by decide))
  let αY : (Δ[2] : SSet.{u}) ⟶ Y := hsq.lift
  let α_map : (Δ[2] : SSet.{u}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.yonedaEquiv.symm t) αY hsq.fac_right.symm
  refine ⟨SSet.yonedaEquiv α_map, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_delta_comp_ref]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hu.symm
    · rw [Category.assoc, pullback.lift_snd]
      have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
      rw [← hι, Category.assoc, hsq.fac_left, SSet.horn₂₁.isPushout.inl_desc]
  · rw [← yonedaEquiv_delta_comp_ref]
    rw [← SSet.yonedaEquiv.symm.apply_eq_iff_eq, Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      exact hv.symm
    · rw [Category.assoc, pullback.lift_snd]
      have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
      rw [← hι, Category.assoc, hsq.fac_left, SSet.horn₂₁.isPushout.inr_desc]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-! ## Section 2: General Left-Roof & Vertical-Equivalence Reductions -/

/-- **1-step left-roof property for a functor of quasicategories `ell : A ⟶ L`**:
every edge `e : ell(x) ⟶ y` in `L` starting at the image of a vertex `x : A` factors via a
2-simplex `csTop` through `ell(f_A)` for some edge `f_A : A _⦋1⦌` with source `x` and an
equivalence `w_L : y ⟶ ell(d₀ f_A)` in `L`. -/
def QCatLeftRoofProperty {A L : SSet.QCat.{u}} (ell : A ⟶ L) : Prop :=
  let _ : SSet.Quasicategory L.obj := L.property
  ∀ (x : A.obj _⦋0⦌) (y : L.obj _⦋0⦌) (e : SSet.Edge (ell.hom.app (op ⦋0⦌) x) y),
    ∃ (f_A : A.obj _⦋1⦌) (hf_src : A.obj.δ (1 : Fin 2) f_A = x)
      (w_L : SSet.Edge y (ell.hom.app (op ⦋0⦌) (A.obj.δ (0 : Fin 2) f_A))),
      EdgeIsEquivalence w_L ∧
      Nonempty (SSet.Edge.CompStruct e w_L
        (SSet.Edge.castEndpoints
          (congrArg (ell.hom.app (op ⦋0⦌)) hf_src.symm)
          rfl
          ((SSet.Edge.mk' f_A).map ell.hom)))

/-- **Vertical essential surjectivity of `arrowVertexBaseChangeFirstMap (δ 1) ell`**:
every vertex `b` of `arrowVertexBaseChangeQCat (δ 1) ell` admits a vertical equivalence `σ`
(over `σ₀(fst b)`) to the image of some arrow `f_A : A.obj _⦋1⦌`. -/
def SourceBaseChangeVerticalEquiv {A L : SSet.QCat.{u}} (ell : A ⟶ L) : Prop :=
  let v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  let B := arrowVertexBaseChangeQCat v ell
  let r₁ := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp v L.obj
  let _ : SSet.Quasicategory B.obj := B.property
  ∀ b : B.obj _⦋0⦌,
    ∃ (f_A : A.obj _⦋1⦌) (σ : B.obj _⦋1⦌),
      B.obj.δ (1 : Fin 2) σ = b ∧
      B.obj.δ (0 : Fin 2) σ =
        (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) ∧
      (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1) ((pullback.fst r₁ pL).app (op ⦋0⦌) b) ∧
      EdgeIsEquivalence (SSet.Edge.mk' σ)

/-- **Left-roof property implies vertical essential surjectivity** of
`arrowVertexBaseChangeFirstMap (δ 1) ell`, for arbitrary `A L : SSet.QCat.{u}`. -/
theorem sourceBaseChangeVerticalEquiv_of_leftRoof {A L : SSet.QCat.{u}} (ell : A ⟶ L)
    (hRoof : QCatLeftRoofProperty ell) :
    SourceBaseChangeVerticalEquiv ell := by
  intro b
  let v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  let B := arrowVertexBaseChangeQCat v ell
  let r₁ := (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  let pL := internalHomPrecomp v L.obj
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj A.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[1] : SSet.{u})).obj L.obj) := quasicategory_ihom
  let _ : SSet.Quasicategory ((ihom (Δ[0] : SSet.{u})).obj L.obj) := quasicategory_ihom
  let a0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋0⦌ := (pullback.fst r₁ pL).app (op ⦋0⦌) b
  let zA : A.obj _⦋0⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) a0
  obtain ⟨e_L, he_L⟩ := arrowVertexOfEdge_surj ((pullback.snd r₁ pL).app (op ⦋0⦌) b)
  have he_L_src : L.obj.δ (1 : Fin 2) e_L = ell.hom.app (op ⦋0⦌) zA := by
    rw [← arrowVertexOfEdge_eval0_ref, he_L]
    have hpb := congrArg (fun φ ↦ φ.app (op ⦋0⦌) b) (pullback.condition (f := r₁) (g := pL))
    have h1 := congrArg
      ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)) hpb.symm
    have hlhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL ≫ pL).app (op ⦋0⦌) b) =
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋0⦌)
          ((pullback.snd r₁ pL).app (op ⦋0⦌) b) := by
      change ((pullback.snd r₁ pL ≫ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc, internalHomPrecomp_delta1_comp_eval0_ref]; rfl
    have hrhs : (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
          ((pullback.fst r₁ pL ≫ r₁).app (op ⦋0⦌) b) =
        ell.hom.app (op ⦋0⦌) zA := by
      change ((pullback.fst r₁ pL ≫ r₁) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) b = _
      rw [Category.assoc]; dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0_ref, ihom_map_comp_eval0_ref]; rfl
    rw [← hlhs, ← hrhs]; exact h1
  let eEdge : SSet.Edge (ell.hom.app (op ⦋0⦌) zA) (L.obj.δ (0 : Fin 2) e_L) :=
    SSet.Edge.mk e_L he_L_src rfl
  dsimp only [QCatLeftRoofProperty] at hRoof
  obtain ⟨f_A, hf_src, w_L, hw_equiv, ⟨csTop⟩⟩ := hRoof zA (L.obj.δ (0 : Fin 2) e_L) eEdge
  let ef := SSet.Edge.castEndpoints
    (congrArg (ell.hom.app (op ⦋0⦌)) hf_src.symm)
    rfl
    ((SSet.Edge.mk' f_A).map ell.hom)
  let csBot : SSet.Edge.CompStruct (SSet.Edge.id _) ef ef := SSet.Edge.CompStruct.idComp ef
  have hdiag : L.obj.δ (1 : Fin 3) csTop.simplex = L.obj.δ (1 : Fin 3) csBot.simplex :=
    csTop.d₁.trans csBot.d₁.symm
  let sqL := arrowSquareMap csTop.simplex csBot.simplex hdiag
  have hcompat : (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) ≫ r₁ =
      sqL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext_ref
    rw [Category.assoc, Category.assoc, Category.assoc sqL, internalHomPrecomp_delta1_comp_eval0_ref]
    have hr₁_ev : r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      dsimp only [r₁]
      rw [Category.assoc, internalHomPrecomp_id_comp_eval0_ref, ihom_map_comp_eval0_ref]
    rw [hr₁_ev]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp sqL, arrowSquareMap_eval0, csBot.d₂]
    rw [← Category.assoc, ← edge_id_yonedaEquiv_ref, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    have hid_map : ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom).app (op ⦋1⦌))
        (SSet.Edge.id a0).edge = (SSet.Edge.id (ell.hom.app (op ⦋0⦌) zA)).edge :=
      congrArg SSet.Edge.edge (SSet.Edge.map_id a0
        (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom))
    exact hid_map
  let σ_map : (Δ[1] : SSet.{u}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm a0) sqL hcompat
  let σ : (pullback r₁ pL) _⦋1⦌ := SSet.yonedaEquiv σ_map
  have hσ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1) a0 := by
    change ((pullback.fst r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, ← edge_id_yonedaEquiv_ref,
      Equiv.apply_symm_apply]; rfl
  have hσ_snd : (pullback.snd r₁ pL).app (op ⦋1⦌) σ = SSet.yonedaEquiv sqL := by
    change ((pullback.snd r₁ pL).app (op ⦋1⦌)) (SSet.yonedaEquiv σ_map) = _
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have hsqL_equiv : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv sqL)) := by
    apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1_ref
    · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
          (SSet.Edge.id (ell.hom.app (op ⦋0⦌) zA)).edge :=
        (arrowSquareMap_eval0 csTop.simplex csBot.simplex hdiag).trans csBot.d₂
      exact edgeIsEquivalence_of_edge_eq_ref (edgeIsEquivalence_id _) hev0.symm
    · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv sqL)).map
          (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge = w_L.edge :=
        (arrowSquareMap_eval1 csTop.simplex csBot.simplex hdiag).trans csTop.d₀
      exact edgeIsEquivalence_of_edge_eq_ref hw_equiv hev1.symm
  have hσ_equiv : EdgeIsEquivalence (SSet.Edge.mk' σ) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
    exact pullback_vertical_edge_isEquivalence r₁ pL σ a0 hσ_fst
      (edgeIsEquivalence_of_edge_eq_ref hsqL_equiv hσ_snd.symm)
  have hσ_d1 : (pullback r₁ pL).δ (1 : Fin 2) σ = b := by
    rw [← yonedaEquiv_delta_comp_ref]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have hconst : SSet.stdSimplex.δ (1 : Fin 2) ≫
          SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, hconst, Category.id_comp]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_ref, arrowSquareMap_src, csTop.d₂,
        SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      exact he_L
  have hσ_d0 : (pullback r₁ pL).δ (0 : Fin 2) σ =
      (arrowVertexBaseChangeFirstMap v ell).hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    rw [← yonedaEquiv_delta_comp_ref]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      have hconst : SSet.stdSimplex.δ (0 : Fin 2) ≫
          SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [← Category.assoc, hconst, Category.id_comp]
      apply ihom_stdSimplexZero_hom_ext_ref
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hfst_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL =
          internalHomPrecomp v A.obj := pullback.lift_fst _ _ _
      rw [Category.assoc, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      change zA = ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.fst r₁ pL ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A)
      erw [← Category.assoc, hfst_phi]
      change zA = (internalHomPrecomp (SSet.stdSimplex.δ (1 : Fin 2)) A.obj ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A)
      rw [internalHomPrecomp_delta1_comp_eval0_ref,
        arrowVertexOfEdge_eval0_ref, hf_src]
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_ref, arrowSquareMap_tgt, csBot.d₀]
      have hef_edge : ef.edge = ell.hom.app (op ⦋1⦌) f_A :=
        castEndpoints_edge_ref _ _ ((SSet.Edge.mk' f_A).map ell.hom)
      rw [hef_edge, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      have hsnd_phi : (arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom :=
        pullback.lift_snd _ _ _
      change arrowVertexOfEdge (ell.hom.app (op ⦋1⦌) f_A) =
        ((arrowVertexBaseChangeFirstMap v ell).hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌)
          (arrowVertexOfEdge f_A)
      rw [hsnd_phi]
      unfold arrowVertexOfEdge
      change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A))) =
        SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom)
      congr 1
      apply MonoidalClosed.uncurry_injective
      unfold MonoidalClosed.curry'
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp, MonoidalClosed.uncurry_natural_right,
        MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
      ext U ⟨w, _⟩
      have hsym : SSet.yonedaEquiv.symm (ell.hom.app (op ⦋1⦌) f_A) = SSet.yonedaEquiv.symm f_A ≫ ell.hom := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hsym]; rfl
  exact ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩

/-- **General left-roof 2-simplex factorization from vertical essential surjectivity**:
for ANY `A L : SSet.QCat.{u}`, `W : EdgeMarking A.obj`, and `ell : A ⟶ L`,
`SourceBaseChangeVerticalEquiv ell` implies
`IterArrowVertexBaseChangeLeftEdgeFactorization (δ 1) W ell`. -/
theorem iterArrowVertexBaseChange_leftEdgeFactorization_of_verticalEquiv
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hVertEq : SourceBaseChangeVerticalEquiv ell) :
    IterArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) W ell := by
  intro e_B he_B
  let v : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) := SSet.stdSimplex.δ (1 : Fin 2)
  let B := arrowVertexBaseChangeQCat v ell
  let r₁ : (ihom (Δ[0] : SSet.{u})).obj A.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj :=
    (ihom (Δ[0] : SSet.{u})).map ell.hom ≫ internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj
  have hr₁_eq : r₁ = (ihom (Δ[0] : SSet.{u})).map ell.hom := by
    dsimp [r₁]
    rw [show internalHomPrecomp (𝟙 (Δ[0] : SSet.{u})) L.obj = 𝟙 _ by unfold internalHomPrecomp; simp]
    exact Category.comp_id _
  let pL : (ihom (Δ[1] : SSet.{u})).obj L.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj :=
    internalHomPrecomp v L.obj
  let φ := arrowVertexBaseChangeFirstMap v ell
  let _ : SSet.Quasicategory A.obj := A.property
  let _ : SSet.Quasicategory L.obj := L.property
  let _ : SSet.Quasicategory B.obj := B.property
  have : SSet.InnerFibration pL := (qcatIsofibration_functorQCatRestriction v L).innerFibration
  let e0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋1⦌ := (pullback.fst r₁ pL).app (op ⦋1⦌) e_B
  let e_A : A.obj _⦋1⦌ :=
    (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) e0
  have he_A_marked : W.marked e_A :=
    he_B.1 (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have heB_snd_equiv : EdgeIsEquivalence ((SSet.Edge.mk' e_B).map (pullback.snd r₁ pL)) :=
    he_B.2
  -- Step 1: Vertical equivalence σ : d₀(e_B) ⟶ φ(arrowVertexOfEdge f_A) over σ₀(d₀ e0).
  obtain ⟨f_A, σ, hσ_d1, hσ_d0, hσ_fst, hσ_equiv⟩ := hVertEq (B.obj.δ (0 : Fin 2) e_B)
  -- Step 2: Lift (e_B, σ) over t1 = σ₁(e0) in Fun(Δ[0], A).
  let t1 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (1 : Fin 2) e0
  have ht1_d2 : ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (2 : Fin 3) t1 = e0 := by
    simpa [t1] using hom_apply_eq_ref (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (1 : Fin 2))) e0
  have ht1_d0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 3) t1 =
      ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
        (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 2) e0) := by
    simpa [t1] using hom_apply_eq_ref (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_of_le
      (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
  have hσ_fst' : (pullback.fst r₁ pL).app (op ⦋1⦌) σ =
      ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 3) t1 := by
    rw [hσ_fst, ht1_d0]
    congr 1
    exact (natTrans_delta_apply_ref (pullback.fst r₁ pL) (0 : Fin 2) e_B).symm
  obtain ⟨α_B, hα_d2, hα_d0, hα_fst⟩ :=
    pullback_horn21_lift_over_ref r₁ pL e_B σ t1 hσ_d1.symm ht1_d2.symm hσ_fst'
  let τ : B.obj _⦋1⦌ := B.obj.δ (1 : Fin 3) α_B
  have hτ_fst : (pullback.fst r₁ pL).app (op ⦋1⦌) τ = e0 := by
    change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = e0
    rw [← natTrans_delta_apply_ref (pullback.fst r₁ pL) (1 : Fin 3) α_B, hα_fst]
    simpa [t1] using hom_apply_eq_ref (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (1 : Fin 2))) e0
  have hτ_d0 : B.obj.δ (0 : Fin 2) τ = φ.hom.app (op ⦋0⦌) (arrowVertexOfEdge f_A) := by
    have h0 : (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) =
        (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (0 : Fin 3) α_B) :=
      hom_apply_eq_ref ((pullback r₁ pL).δ_comp_δ (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide)) α_B
    change (pullback r₁ pL).δ (0 : Fin 2) ((pullback r₁ pL).δ (1 : Fin 3) α_B) = _
    rw [h0, hα_d0]
    exact hσ_d0
  have hτ_snd_equiv : EdgeIsEquivalence (SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have h2 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (2 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (2 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) e_B := by
        rw [← hα_d2]
        exact natTrans_delta_apply_ref (pullback.snd r₁ pL) (2 : Fin 3) α_B
      exact edgeIsEquivalence_of_edge_eq_ref heB_snd_equiv heq.symm
    have h0 : EdgeIsEquivalence (SSet.Edge.mk' (((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (0 : Fin 3)
        ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B))) := by
      have heq : ((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (0 : Fin 3)
          ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) =
          (pullback.snd r₁ pL).app (op ⦋1⦌) σ := by
        rw [← hα_d0]
        exact natTrans_delta_apply_ref (pullback.snd r₁ pL) (0 : Fin 3) α_B
      exact edgeIsEquivalence_of_edge_eq_ref (hσ_equiv.map (pullback.snd r₁ pL)) heq.symm
    have h1 := edgeIsEquivalence_d1_of_d2_d0_ref ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) h2 h0
    have heq1 : (pullback.snd r₁ pL).app (op ⦋1⦌) τ =
        ((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (1 : Fin 3) ((pullback.snd r₁ pL).app (op ⦋2⦌) α_B) :=
      (natTrans_delta_apply_ref (pullback.snd r₁ pL) (1 : Fin 3) α_B).symm
    exact edgeIsEquivalence_of_edge_eq_ref h1 heq1.symm
  -- Step 3: Decompose snd(τ) as arrowSquareMap τ₀ τ₁ hτ_diag.
  obtain ⟨τ₀, τ₁, hτ_diag, hτ_eq⟩ := arrowSquareMap_of_edge ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)
  have hτ1_d0 : L.obj.δ (0 : Fin 3) τ₁ = ell.hom.app (op ⦋1⦌) f_A := by
    apply arrowVertexOfEdge_injective_ref
    have htgt : ((ihom (Δ[1] : SSet.{u})).obj L.obj).δ (0 : Fin 2)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = arrowVertexOfEdge (L.obj.δ (0 : Fin 3) τ₁) := by
      rw [← hτ_eq]; exact arrowSquareMap_tgt τ₀ τ₁ hτ_diag
    rw [← htgt]
    have hnat := natTrans_delta_apply_ref (pullback.snd r₁ pL) (0 : Fin 2) τ
    rw [hnat]
    erw [hτ_d0]
    have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
        internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom :=
      pullback.lift_snd _ _ _
    change (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
    rw [hsnd_phi]
    unfold arrowVertexOfEdge
    change SSet.unitHomEquiv _ (MonoidalClosed.curry' (SSet.yonedaEquiv.symm f_A) ≫
      internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom) = _
    congr 1
    apply MonoidalClosed.uncurry_injective
    unfold MonoidalClosed.curry'
    have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj = 𝟙 _ := by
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
    have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
        ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) = L.obj.δ (2 : Fin 3) τ₁ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval0 τ₀ τ₁ hτ_diag
    rw [← hev0]
    have hcond : (pullback.snd r₁ pL ≫ pL).app (op ⦋1⦌) τ = (pullback.fst r₁ pL ≫ r₁).app (op ⦋1⦌) τ :=
      hom_apply_eq_ref (congrArg (fun f : B.obj ⟶ (ihom (Δ[0] : SSet.{u})).obj L.obj ↦ f.app (op ⦋1⦌))
        pullback.condition.symm) τ
    have hcond' := congrArg ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
      (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌)) hcond
    have hlhs : (pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :=
      internalHomPrecomp_delta1_comp_eval0_ref L.obj
    have hrhs : (r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) =
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ ell.hom := by
      rw [hr₁_eq]
      exact ihom_map_comp_eval_ref ell.hom (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))
    change (pullback.snd r₁ pL ≫ pL ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ =
      (pullback.fst r₁ pL ≫ r₁ ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) τ at hcond'
    rw [hlhs, hrhs] at hcond'
    change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) ((pullback.snd r₁ pL).app (op ⦋1⦌) τ) =
      ell.hom.app (op ⦋1⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) ((pullback.fst r₁ pL).app (op ⦋1⦌) τ)) at hcond'
    simpa [e_A, hτ_fst] using hcond'
  have hτ0_d0_equiv : EdgeIsEquivalence (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) τ₀)) := by
    have hev1 : ((SSet.Edge.mk' ((pullback.snd r₁ pL).app (op ⦋1⦌) τ)).map
        (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge = L.obj.δ (0 : Fin 3) τ₀ := by
      rw [← hτ_eq]; exact arrowSquareMap_eval1 τ₀ τ₁ hτ_diag
    exact edgeIsEquivalence_of_edge_eq_ref (EdgeIsEquivalence.map hτ_snd_equiv _) hev1
  -- Step 4: Compose e_A and f_A in A via Λ[2, 1], and build sqA in Fun(Δ[1], A).
  have hef_match : A.obj.δ (0 : Fin 2) e_A = A.obj.δ (1 : Fin 2) f_A := by
    have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
      pullback.lift_fst _ _ _
    have h1 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (0 : Fin 2) τ)) =
        A.obj.δ (1 : Fin 2) f_A := by
      rw [hτ_d0]
      change ((φ.hom ≫ pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [hfst_phi]
      change (internalHomPrecomp (SSet.stdSimplex.δ 1) A.obj ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌) (arrowVertexOfEdge f_A) = _
      rw [internalHomPrecomp_delta1_comp_eval0_ref]
      exact arrowVertexOfEdge_eval0_ref f_A
    have h2 : (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((pullback.fst r₁ pL).app (op ⦋0⦌) (B.obj.δ (0 : Fin 2) τ)) =
        A.obj.δ (0 : Fin 2) e_A := by
      have hnat1 := natTrans_delta_apply_ref (pullback.fst r₁ pL) (0 : Fin 2) τ
      have hnat2 := natTrans_delta_apply_ref (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (0 : Fin 2) e0
      erw [← hnat1, hτ_fst]
      exact hnat2.symm
    exact h2.symm.trans h1
  have hhornA_compat : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_A =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f_A := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply]
    exact hef_match
  obtain ⟨σA_map, hσA_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₂₁.isPushout.desc (SSet.yonedaEquiv.symm e_A) (SSet.yonedaEquiv.symm f_A) hhornA_compat)
  let σA : A.obj _⦋2⦌ := SSet.yonedaEquiv σA_map
  have hσA_d2 : A.obj.δ (2 : Fin 3) σA = e_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₀₁ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (2 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inl_desc] at hface
    rw [← yonedaEquiv_delta_comp_ref, ← hface, Equiv.apply_symm_apply]
  have hσA_d0 : A.obj.δ (0 : Fin 3) σA = f_A := by
    have hface := congrArg (fun k ↦ SSet.horn₂₁.ι₁₂ ≫ k) hσA_ext
    have hι : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 (1 : Fin 3)).ι = SSet.stdSimplex.δ (0 : Fin 3) := rfl
    rw [← Category.assoc, hι] at hface
    rw [SSet.horn₂₁.isPushout.inr_desc] at hface
    rw [← yonedaEquiv_delta_comp_ref, ← hface, Equiv.apply_symm_apply]
  let g_A : A.obj _⦋1⦌ := A.obj.δ (1 : Fin 3) σA
  have hdiagA : A.obj.δ (1 : Fin 3) (A.obj.σ (1 : Fin 2) g_A) = A.obj.δ (1 : Fin 3) σA := by
    simpa [g_A] using hom_apply_eq_ref (A.obj.δ_comp_σ_self (i := (1 : Fin 2))) g_A
  let sqA : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj A.obj :=
    arrowSquareMap (A.obj.σ (1 : Fin 2) g_A) σA hdiagA
  have hsqA_marked : (pointwiseEdgeMarking (Δ[1] : SSet.{u}) W).marked
      (SSet.yonedaEquiv sqA) := by
    intro x
    rcases (show SSet.stdSimplex.obj₀Equiv x = (0 : Fin 2) ∨ SSet.stdSimplex.obj₀Equiv x = (1 : Fin 2) by
      generalize SSet.stdSimplex.obj₀Equiv x = k; fin_cases k <;> simp) with hx | hx
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev0 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A := by
        rw [arrowSquareMap_eval0, hσA_d2]
      rw [hev0]
      exact he_A_marked
    · have hx' : x = SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [hx']
      have hev1 : (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) =
          A.obj.σ (0 : Fin 1) (A.obj.δ (0 : Fin 2) g_A) := by
        rw [arrowSquareMap_eval1]
        simpa [g_A] using hom_apply_eq_ref (A.obj.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)) g_A
      rw [hev1]
      exact W.id_marked _
  -- Step 5: Fill Λ[3, 2] horn in L on (F0 = ell σA, F1 = τ₁, F3 = σ₀(ell e_A)).
  let F0 : L.obj _⦋2⦌ := ell.hom.app (op ⦋2⦌) σA
  let F1 : L.obj _⦋2⦌ := τ₁
  let F3 : L.obj _⦋2⦌ := L.obj.σ (0 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A)
  have hF02 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F1 =
      SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply]
    have hr : L.obj.δ (1 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F3] using hom_apply_eq_ref (L.obj.δ_comp_σ_succ (i := (0 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hτ1_d2.trans hr.symm
  have hF12 : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F3 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply]
    have hl : L.obj.δ (2 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) e_A :=
      (natTrans_delta_apply_ref ell.hom (2 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d2)
    have hr : L.obj.δ (0 : Fin 3) F3 = ell.hom.app (op ⦋1⦌) e_A := by
      simpa [F3] using hom_apply_eq_ref (L.obj.δ_comp_σ_self (i := (0 : Fin 2))) (ell.hom.app (op ⦋1⦌) e_A)
    exact hl.trans hr.symm
  have hF23 : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F0 =
      SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm F1 := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply,
      yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply]
    have hl : L.obj.δ (0 : Fin 3) F0 = ell.hom.app (op ⦋1⦌) f_A :=
      (natTrans_delta_apply_ref ell.hom (0 : Fin 3) σA).trans (congrArg (ell.hom.app (op ⦋1⦌)) hσA_d0)
    exact hl.trans hτ1_d0.symm
  obtain ⟨T2_map, hT2_ext⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide)
    (SSet.horn₃₂.desc (SSet.yonedaEquiv.symm F0) (SSet.yonedaEquiv.symm F1) (SSet.yonedaEquiv.symm F3)
      hF02 hF12 hF23)
  let T2 : L.obj _⦋3⦌ := SSet.yonedaEquiv T2_map
  have hT2_d0 : L.obj.δ (0 : Fin 4) T2 = F0 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₀ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F0 = SSet.stdSimplex.δ (0 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_ref, ← hmap, Equiv.apply_symm_apply]
  have hT2_d1 : L.obj.δ (1 : Fin 4) T2 = F1 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₁ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F1 = SSet.stdSimplex.δ (1 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_ref, ← hmap, Equiv.apply_symm_apply]
  have hT2_d3 : L.obj.δ (3 : Fin 4) T2 = F3 := by
    have hface := congrArg (fun k ↦ SSet.horn₃₂.ι₃ ≫ k) hT2_ext
    have hmap : SSet.yonedaEquiv.symm F3 = SSet.stdSimplex.δ (3 : Fin 4) ≫ T2_map := by
      simpa [← Category.assoc] using hface
    rw [← yonedaEquiv_delta_comp_ref, ← hmap, Equiv.apply_symm_apply]
  -- Step 6: Build the 3-shuffle prism arrowPrismMap T0 T1 T2 in Fun(Δ[1], L) and lift to B.
  let T1 : L.obj _⦋3⦌ := L.obj.σ (2 : Fin 3) (L.obj.δ (2 : Fin 4) T2)
  let T0 : L.obj _⦋3⦌ := L.obj.σ (2 : Fin 3) τ₀
  have hT01 : L.obj.δ (1 : Fin 4) T0 = L.obj.δ (1 : Fin 4) T1 := by
    have hl : L.obj.δ (1 : Fin 4) T0 = L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) τ₀) := by
      simpa [T0] using hom_apply_eq_ref (L.obj.δ_comp_σ_of_le (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide)) τ₀
    have hr : L.obj.δ (1 : Fin 4) T1 = L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T2)) := by
      simpa [T1] using hom_apply_eq_ref (L.obj.δ_comp_σ_of_le (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide))
        (L.obj.δ (2 : Fin 4) T2)
    rw [hl, hr]
    congr 1
    have hdd := hom_apply_eq_ref (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
    change L.obj.δ (1 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (1 : Fin 4) T2) at hdd
    rw [hdd, hT2_d1]
    exact hτ_diag
  have hT12 : L.obj.δ (2 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
    simpa [T1] using hom_apply_eq_ref (L.obj.δ_comp_σ_self (i := (2 : Fin 3))) (L.obj.δ (2 : Fin 4) T2)
  let prismL : (Δ[2] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj L.obj :=
    arrowPrismMap T0 T1 T2 hT01 hT12
  let t0 : ((ihom (Δ[0] : SSet.{u})).obj A.obj) _⦋2⦌ :=
    ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 2) e0
  have hprism_compat : SSet.yonedaEquiv.symm t0 ≫ r₁ = prismL ≫ pL := by
    apply ihom_stdSimplexZero_hom_ext_ref
    apply SSet.yonedaEquiv.injective
    have hl : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm t0 ≫ r₁) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F3 := by
      rw [hr₁_eq, Category.assoc, ihom_map_comp_eval_ref, ← Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hnat := hom_apply_eq_ref ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).naturality (SimplexCategory.σ (0 : Fin 2)).op) e0
      have hnat2 := hom_apply_eq_ref (ell.hom.naturality (SimplexCategory.σ (0 : Fin 2)).op) e_A
      change ell.hom.app (op ⦋2⦌) ((internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t0) = F3
      rw [show (internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
        (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋2⦌) t0 = A.obj.σ (0 : Fin 2) e_A from hnat]
      exact hnat2
    have hr : SSet.yonedaEquiv ((prismL ≫ pL) ≫
        internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) L.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = F3 := by
      rw [Category.assoc, internalHomPrecomp_delta1_comp_eval0_ref, SSet.yonedaEquiv_comp]
      exact (arrowPrismMap_eval0 T0 T1 T2 hT01 hT12).trans hT2_d3
    exact hl.trans hr.symm
  let P_map : (Δ[2] : SSet.{u}) ⟶ pullback r₁ pL :=
    pullback.lift (SSet.yonedaEquiv.symm t0) prismL hprism_compat
  let P_B : (pullback r₁ pL) _⦋2⦌ := SSet.yonedaEquiv P_map
  have hPB_fst : (pullback.fst r₁ pL).app (op ⦋2⦌) P_B = t0 := by
    change ((pullback.fst r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = t0
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hPB_d0 : (pullback r₁ pL).δ (0 : Fin 3) P_B =
      φ.hom.app (op ⦋1⦌) (SSet.yonedaEquiv sqA : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌) := by
    rw [← yonedaEquiv_delta_comp_ref]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply ihom_stdSimplexZero_hom_ext_ref
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply]
      have hfst_phi : φ.hom ≫ pullback.fst r₁ pL = internalHomPrecomp v A.obj :=
        pullback.lift_fst _ _ _
      have h1 : ((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (0 : Fin 3) t0 = e0 := by
        simpa [t0] using hom_apply_eq_ref (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_self (i := (0 : Fin 2))) e0
      rw [h1]
      have hr : SSet.yonedaEquiv ((SSet.yonedaEquiv.symm (φ.hom.app (op ⦋1⦌)
            (SSet.yonedaEquiv sqA : ((ihom (Δ[1] : SSet.{u})).obj A.obj) _⦋1⦌)) ≫
          pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = e_A := by
        rw [SSet.yonedaEquiv_comp]
        erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        change ((φ.hom ≫ pullback.fst r₁ pL) ≫ internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        erw [hfst_phi]
        change (internalHomPrecomp (SSet.stdSimplex.δ 1) A.obj ≫
          internalHomEvaluationAtVertex (Δ[0] : SSet.{u}) A.obj
            (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋1⦌) (SSet.yonedaEquiv sqA) = e_A
        rw [internalHomPrecomp_delta1_comp_eval0_ref]
        exact (arrowSquareMap_eval0 (A.obj.σ (1 : Fin 2) g_A) σA hdiagA).trans hσA_d2
      exact hr.symm
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_ref, arrowPrismMap_d0]
      have hsnd_phi : φ.hom ≫ pullback.snd r₁ pL =
          internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj ≫ (ihom (Δ[1] : SSet.{u})).map ell.hom :=
        pullback.lift_snd _ _ _
      rw [SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      change SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (0 : Fin 4) T1) (L.obj.δ (0 : Fin 4) T2) _) =
        (φ.hom ≫ pullback.snd r₁ pL).app (op ⦋1⦌) (SSet.yonedaEquiv sqA)
      rw [hsnd_phi]
      have hpre_id : internalHomPrecomp (𝟙 (Δ[1] : SSet.{u})) A.obj = 𝟙 _ := by
        unfold internalHomPrecomp; simp
      rw [hpre_id, Category.id_comp]
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp sqA ((ihom (Δ[1] : SSet.{u})).map ell.hom))
      congr 1
      have hT1_d0 : L.obj.δ (0 : Fin 4) T1 = ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A) := by
        have hl : L.obj.δ (0 : Fin 4) T1 = L.obj.σ (1 : Fin 2) (L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2)) := by
          simpa [T1] using hom_apply_eq_ref (L.obj.δ_comp_σ_of_le (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide))
            (L.obj.δ (2 : Fin 4) T2)
        have hdd := hom_apply_eq_ref (L.obj.δ_comp_δ (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)) T2
        change L.obj.δ (0 : Fin 3) (L.obj.δ (2 : Fin 4) T2) = L.obj.δ (1 : Fin 3) (L.obj.δ (0 : Fin 4) T2) at hdd
        rw [hl, hdd, hT2_d0]
        have hnat1 := natTrans_delta_apply_ref ell.hom (1 : Fin 3) σA
        have hnat2 := hom_apply_eq_ref (ell.hom.naturality (SimplexCategory.σ (1 : Fin 2)).op) g_A
        change L.obj.σ (1 : Fin 2) (L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA)) = _
        rw [show L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) = ell.hom.app (op ⦋1⦌) g_A from hnat1]
        exact hnat2.symm
      have hdiagL : L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A)) =
          L.obj.δ (1 : Fin 3) (ell.hom.app (op ⦋2⦌) σA) := by
        rw [natTrans_delta_apply_ref, natTrans_delta_apply_ref, hdiagA]
      trans arrowSquareMap (ell.hom.app (op ⦋2⦌) (A.obj.σ (1 : Fin 2) g_A)) (ell.hom.app (op ⦋2⦌) σA) hdiagL
      · congr 1
      · exact arrowSquareMap_comp_ihom_map_ref ell.hom (A.obj.σ (1 : Fin 2) g_A) σA hdiagA hdiagL
  have hPB_d1 : (pullback r₁ pL).δ (1 : Fin 3) P_B = τ := by
    rw [← yonedaEquiv_delta_comp_ref]
    apply SSet.yonedaEquiv.symm.injective; rw [Equiv.symm_apply_apply]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_ref, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [hτ_fst]
      simpa [t0] using hom_apply_eq_ref (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_succ (i := (0 : Fin 2))) e0
    · rw [Category.assoc, pullback.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp_ref, arrowPrismMap_d1, SSet.yonedaEquiv_comp]
      erw [Equiv.apply_symm_apply]
      rw [← hτ_eq]
      have hT0_d2 : L.obj.δ (2 : Fin 4) T0 = τ₀ := by
        simpa [T0] using hom_apply_eq_ref (L.obj.δ_comp_σ_self (i := (2 : Fin 3))) τ₀
      congr 1
      congr 1
  have hPB_d2_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (2 : Fin 3) P_B)) := by
    let _ : SSet.Quasicategory (pullback r₁ pL) := B.property
    have hfst : (pullback.fst r₁ pL).app (op ⦋1⦌) (B.obj.δ (2 : Fin 3) P_B) =
        ((ihom (Δ[0] : SSet.{u})).obj A.obj).σ (0 : Fin 1)
          (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e0) := by
      change (pullback.fst r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (2 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_ref (pullback.fst r₁ pL) (2 : Fin 3) P_B, hPB_fst]
      simpa [t0] using hom_apply_eq_ref (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ_comp_σ_of_gt
        (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e0
    have hdiag2 : L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) =
        L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T1) := by
      have h1 := hom_apply_eq_ref (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T0
      have h2 := hom_apply_eq_ref (L.obj.δ_comp_δ (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T1
      change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T0) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T0) at h1
      change L.obj.δ (1 : Fin 3) (L.obj.δ (3 : Fin 4) T1) = L.obj.δ (2 : Fin 3) (L.obj.δ (1 : Fin 4) T1) at h2
      rw [h1, h2, hT01]
    have hsnd : (pullback.snd r₁ pL).app (op ⦋1⦌) (B.obj.δ (2 : Fin 3) P_B) =
        SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2) := by
      change (pullback.snd r₁ pL).app (op ⦋1⦌) ((pullback r₁ pL).δ (2 : Fin 3) P_B) = _
      rw [← natTrans_delta_apply_ref (pullback.snd r₁ pL) (2 : Fin 3) P_B]
      have hP_snd : (pullback.snd r₁ pL).app (op ⦋2⦌) P_B = SSet.yonedaEquiv prismL := by
        change ((pullback.snd r₁ pL).app (op ⦋2⦌)) (SSet.yonedaEquiv P_map) = _
        rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
      rw [hP_snd]
      exact arrowPrismMap_d2 T0 T1 T2 hT01 hT12
    have hsnd_equiv : EdgeIsEquivalence
        ((SSet.Edge.mk' (B.obj.δ (2 : Fin 3) P_B)).map (pullback.snd r₁ pL)) := by
      have hsq_eq : EdgeIsEquivalence (SSet.Edge.mk' (SSet.yonedaEquiv
          (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))) := by
        apply ihom_arrow_edgeIsEquivalence_of_eval0_eval1_ref
        · have hev0 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).edge =
            (SSet.Edge.id (L.obj.δ (1 : Fin 2) (ell.hom.app (op ⦋1⦌) e_A))).edge := by
            change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
                (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋1⦌)
              (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2)) = _
            rw [arrowSquareMap_eval0]
            have hT1_d3 : L.obj.δ (3 : Fin 4) T1 = L.obj.δ (2 : Fin 4) T2 := by
              simpa [T1] using hom_apply_eq_ref (L.obj.δ_comp_σ_succ (i := (2 : Fin 3))) (L.obj.δ (2 : Fin 4) T2)
            rw [hT1_d3]
            have hdd := hom_apply_eq_ref (L.obj.δ_comp_δ (i := (2 : Fin 3)) (j := (2 : Fin 3)) (by decide)) T2
            change L.obj.δ (2 : Fin 3) (L.obj.δ (3 : Fin 4) T2) = L.obj.δ (2 : Fin 3) (L.obj.δ (2 : Fin 4) T2) at hdd
            rw [← hdd, hT2_d3]
            simpa [F3] using hom_apply_eq_ref (L.obj.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))
              (ell.hom.app (op ⦋1⦌) e_A)
          exact edgeIsEquivalence_of_edge_eq_ref (edgeIsEquivalence_id _) hev0.symm
        · have hev1 : ((SSet.Edge.mk' (SSet.yonedaEquiv
            (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2))).map
            (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
              (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).edge =
            (SSet.Edge.mk' (L.obj.δ (0 : Fin 3) τ₀)).edge := by
            change (internalHomEvaluationAtVertex (Δ[1] : SSet.{u}) L.obj
                (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app (op ⦋1⦌)
              (SSet.yonedaEquiv (arrowSquareMap (L.obj.δ (3 : Fin 4) T0) (L.obj.δ (3 : Fin 4) T1) hdiag2)) =
              L.obj.δ (0 : Fin 3) τ₀
            rw [arrowSquareMap_eval1]
            have hT0_d3 : L.obj.δ (3 : Fin 4) T0 = τ₀ := by
              simpa [T0] using hom_apply_eq_ref (L.obj.δ_comp_σ_succ (i := (2 : Fin 3))) τ₀
            rw [hT0_d3]
          exact edgeIsEquivalence_of_edge_eq_ref hτ0_d0_equiv hev1.symm
      exact edgeIsEquivalence_of_edge_eq_ref hsq_eq hsnd.symm
    exact pullback_vertical_edge_isEquivalence r₁ pL (B.obj.δ (2 : Fin 3) P_B)
      (((ihom (Δ[0] : SSet.{u})).obj A.obj).δ (1 : Fin 2) e0) hfst hsnd_equiv
  have hα_d0_equiv : EdgeIsEquivalence (SSet.Edge.mk' (B.obj.δ (0 : Fin 3) α_B)) :=
    edgeIsEquivalence_of_edge_eq_ref hσ_equiv hα_d0.symm
  exact ⟨SSet.yonedaEquiv sqA, P_B, α_B, hsqA_marked, hPB_fst, hPB_d2_equiv, hPB_d0,
    hα_fst, hα_d2, hPB_d1.symm, hα_d0_equiv⟩

/-- **General left-roof 2-simplex factorization from `QCatLeftRoofProperty`**:
for ANY `A L : SSet.QCat.{u}`, `W : EdgeMarking A.obj`, and `ell : A ⟶ L`,
`QCatLeftRoofProperty ell` implies
`IterArrowVertexBaseChangeLeftEdgeFactorization (δ 1) W ell`. -/
theorem iterArrowVertexBaseChange_leftEdgeFactorization_of_leftRoof
    {A L : SSet.QCat.{u}} (W : EdgeMarking A.obj) (ell : A ⟶ L)
    (hRoof : QCatLeftRoofProperty ell) :
    IterArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (Δ[1] : SSet.{u})) W ell :=
  iterArrowVertexBaseChange_leftEdgeFactorization_of_verticalEquiv W ell
    (sourceBaseChangeVerticalEquiv_of_leftRoof ell hRoof)

end AbstractLeftRoofToReflection

/-! ## Section 3: Direct-DG Iterated Arrow Reflection & Square-Shape Wiring -/

section DirectDGIteratedArrowReflection

open MetrizableBoundedComplexes

/-- Discharges `IterArrowVertexBaseChangeLeftEdgeFactorization` for the direct-DG arrow functor
`Fun(Δ[1], N_dg) ⟶ Fun(Δ[1], L_dg)` from `QCatLeftRoofProperty`. -/
theorem directDG_iteratedSourceBaseChange_leftEdgeFactorization_of_arrowLeftRoof
    (hArrowRoof : QCatLeftRoofProperty
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    IterArrowVertexBaseChangeLeftEdgeFactorization
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
      directDGArrowQCatEdgeMarking
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap) :=
  iterArrowVertexBaseChange_leftEdgeFactorization_of_leftRoof
    directDGArrowQCatEdgeMarking
    (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)
    hArrowRoof

/-- **Discharges `hIterReflect`** (marking reflection for `arrowVertexBaseChangeFirstMap (δ 1)` on
`Fun(Δ[1], N_dg) ⟶ Fun(Δ[1], L_dg)`) from `QCatLeftRoofProperty` on the arrow functor. -/
theorem directDG_iteratedSourceBaseChangeFirstMap_reflectsMarking_of_arrowLeftRoof
    (hArrowRoof : QCatLeftRoofProperty
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    ∀ (Q : SSet.QCat.{1})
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
          (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap))
        F :=
  directDG_iteratedSourceBaseChangeFirstMap_reflectsMarking_of_leftEdgeFactorization
    (directDG_iteratedSourceBaseChange_leftEdgeFactorization_of_arrowLeftRoof hArrowRoof)

/-- **Discharges `hIterFirst`** from iterated strict-vertical localization + arrow-level left roofs. -/
theorem directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical_and_arrowLeftRoof
    (hIterStrictVert : MappingQuasicategoryLocalizationProperty
      (strictVerticalFiberEdgeMarking
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        directDGArrowQCatEdgeMarking)
      (arrowVertexBaseChangeFirstMap
        (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}))
        (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)))
    (hArrowRoof : QCatLeftRoofProperty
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
  directDG_iteratedSourceBaseChangeFirstMap_isWLocalizationEquivalence_of_strictVertical_and_leftEdgeFactorization
    hIterStrictVert
    (directDG_iteratedSourceBaseChange_leftEdgeFactorization_of_arrowLeftRoof hArrowRoof)

/-- **Square-shape mapping localization** wired from arrow localization + iterated strict-vertical
localization + arrow-level left roofs. -/
theorem directDG_mappingLocalization_squareShape_of_arrow_and_iteratedStrictVert_and_arrowLeftRoof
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
    (hArrowRoof : QCatLeftRoofProperty
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    MappingQuasicategoryLocalizationProperty
      (pointwiseDirectDGEdgeMarking SquareShape.{1})
      (functorQCatPostcomp SquareShape.{1} directDGCoherentNerveToLocalizedQCatMap) :=
  directDG_mappingLocalization_squareShape_of_arrow_and_iteratedComponents
    hArrow hIterStrictVert
    (directDG_iteratedSourceBaseChange_leftEdgeFactorization_of_arrowLeftRoof hArrowRoof)

/-- **End-to-end `StableSquareCalculus directDGEquivalenceForcingQCat`** wired via
iterated strict-vertical localization + arrow-level left roofs. -/
noncomputable def directDGEquivalenceForcing_stableSquareCalculus_of_iteratedStrictVert_and_arrowLeftRoof
    (strict : DirectStabilityBridge.DirectDGStrictCornerInput)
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
    (hArrowRoof : QCatLeftRoofProperty
      (functorQCatPostcomp (Δ[1] : SSet.{1}) directDGCoherentNerveToLocalizedQCatMap)) :
    StableSquareCalculus directDGEquivalenceForcingQCat :=
  directDGEquivalenceForcing_stableSquareCalculus_of_iteratedComponents
    strict hVertSource hPbFirst hPoFirst hIterStrictVert
    (directDG_iteratedSourceBaseChange_leftEdgeFactorization_of_arrowLeftRoof hArrowRoof)

end DirectDGIteratedArrowReflection

end LeanLCAExactChallenge.Infinity
