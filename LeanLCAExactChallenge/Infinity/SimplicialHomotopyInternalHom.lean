/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.BicategoricalEquivalenceInternalHom
import LeanLCAExactChallenge.Infinity.SimplicialHomotopyEquivalence

/-! # Internal Homs out of simplicial homotopy equivalences

Precomposition by a simplicial homotopy equivalence induces an adjoint equivalence on
functor quasicategories with a Kan target.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.MonoidalClosed Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

local instance simplicialHomotopyInternalHomQCatHomCategory
    (A B : SSet.QCat.{u}) : Category (A ⟶ B) :=
  SSet.QCat.bicategory.homCategory A B

/-- Applying precomposition to a simplicial homotopy gives an edge between the induced
endomorphisms of a functor complex. -/
noncomputable def internalHomPrecompEdgeOfSimplicialHomotopy
    {X Q : SSet.{u}} {f g : X ⟶ X} (H : SSet.Homotopy f g) :
    SSet.Edge
      (SSet.unitHomEquiv
        ((ihom ((ihom X).obj Q)).obj ((ihom X).obj Q))
        (MonoidalClosed.curry' (internalHomPrecomp f Q)))
      (SSet.unitHomEquiv
        ((ihom ((ihom X).obj Q)).obj ((ihom X).obj Q))
        (MonoidalClosed.curry' (internalHomPrecomp g Q))) :=
  SSet.Edge.castEndpoints
    (internalHomPrecompositionAction_vertex X Q f).symm
    (internalHomPrecompositionAction_vertex X Q g).symm
    ((homotopyInternalHomEdge H).map
      (internalHomPrecompositionAction X Q))

/-- With a Kan target, the edge obtained by precomposing along a simplicial homotopy is an
equivalence edge. -/
theorem internalHomPrecompEdgeOfSimplicialHomotopy_isEquivalence
    {X Q : SSet.{u}} [SSet.KanComplex Q] {f g : X ⟶ X}
    (H : SSet.Homotopy f g) :
    EdgeIsEquivalence (internalHomPrecompEdgeOfSimplicialHomotopy H (Q := Q)) := by
  apply edgeIsEquivalence_of_kan
    ((ihom ((ihom X).obj Q)).obj ((ihom X).obj Q))

set_option maxHeartbeats 800000 in
-- Elaborating the transported internal-Hom endpoints exceeds the default heartbeat budget.
/-- A simplicial homotopy between endomorphisms induces an invertible `2`-cell between their
precomposition maps into a Kan complex. -/
noncomputable def internalHomPrecompTwoIsoOfSimplicialHomotopy
    {X Q : SSet.{u}} [SSet.KanComplex Q] {f g : X ⟶ X}
    (H : SSet.Homotopy f g) :
    (ObjectProperty.homMk (internalHomPrecomp f Q) :
      internalHomQCat X Q inferInstance ⟶ internalHomQCat X Q inferInstance) ≅
      ObjectProperty.homMk (internalHomPrecomp g Q) :=
  twoIsoOfInternalHomEquivalenceEdge
    (internalHomPrecompEdgeOfSimplicialHomotopy H (Q := Q))
    (internalHomPrecompEdgeOfSimplicialHomotopy_isEquivalence H)

set_option maxHeartbeats 1200000 in
-- The bicategorical unit and counit contain two nested internal-Hom transports.
/-- Precomposition by a simplicial homotopy equivalence is an adjoint equivalence of functor
quasicategories with a Kan target. -/
noncomputable def internalHomPrecompBicategoricalEquivalenceOfSimplicialHomotopyEquivalence
    {X Y Q : SSet.{u}} (f : X ⟶ Y)
    (d : SimplicialHomotopyEquivalenceData f) [SSet.KanComplex Q] :
    Bicategory.Equivalence
      (internalHomQCat Y Q inferInstance)
      (internalHomQCat X Q inferInstance) := by
  let HY := internalHomQCat Y Q inferInstance
  let HX := internalHomQCat X Q inferInstance
  let p : HY ⟶ HX := ObjectProperty.homMk (internalHomPrecomp f Q)
  let s : HX ⟶ HY := ObjectProperty.homMk (internalHomPrecomp d.inverse Q)
  let preYId : HY ⟶ HY := ObjectProperty.homMk
    (internalHomPrecomp (𝟙 Y) Q)
  let preYComp : HY ⟶ HY := ObjectProperty.homMk
    (internalHomPrecomp (d.inverse ≫ f) Q)
  let preXId : HX ⟶ HX := ObjectProperty.homMk
    (internalHomPrecomp (𝟙 X) Q)
  let preXComp : HX ⟶ HX := ObjectProperty.homMk
    (internalHomPrecomp (f ≫ d.inverse) Q)
  have hp_comp_s : p ≫ s = preYComp := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact internalHomPrecomp_comp d.inverse f Q
  have hs_comp_p : s ≫ p = preXComp := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact internalHomPrecomp_comp f d.inverse Q
  have hpreYId : preYId = 𝟙 HY := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact congrArg (fun F ↦ F.app Q) (MonoidalClosed.pre_id Y)
  have hpreXId : preXId = 𝟙 HX := by
    apply ObjectProperty.hom_ext SSet.Quasicategory
    exact congrArg (fun F ↦ F.app Q) (MonoidalClosed.pre_id X)
  let counitPreIso : preYComp ≅ preYId :=
    internalHomPrecompTwoIsoOfSimplicialHomotopy d.counit
  let unitPreIso : preXId ≅ preXComp :=
    internalHomPrecompTwoIsoOfSimplicialHomotopy d.unit
  let unit : 𝟙 HY ≅ p ≫ s :=
    (eqToIso hpreYId.symm).trans
      (counitPreIso.symm.trans (eqToIso hp_comp_s.symm))
  let counit : s ≫ p ≅ 𝟙 HX :=
    (eqToIso hs_comp_p).trans
      (unitPreIso.symm.trans (eqToIso hpreXId))
  exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit

/-- The functor-complex map induced by precomposition with a simplicial homotopy equivalence
is a bicategorical equivalence. -/
theorem internalHomPrecomp_isBicategoricalEquivalence_of_simplicialHomotopyEquivalence
    {X Y Q : SSet.{u}} (f : X ⟶ Y)
    (d : SimplicialHomotopyEquivalenceData f) [SSet.KanComplex Q] :
    IsBicategoricalEquivalence
      (ObjectProperty.homMk (internalHomPrecomp f Q) :
        internalHomQCat Y Q inferInstance ⟶ internalHomQCat X Q inferInstance) :=
  ⟨internalHomPrecompBicategoricalEquivalenceOfSimplicialHomotopyEquivalence f d, rfl⟩

end LeanLCAExactChallenge.Infinity
