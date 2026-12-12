/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.EndpointMappingSpaceCoherentInverse

/-! # Pointwise detection of equivalences in functor quasicategories

An edge in an internal-Hom quasicategory `ihom K Q` is an equivalence if and only if its
evaluation at every vertex `x : K _⦋0⦌` is an equivalence in `Q`.

The non-trivial direction (`internalHomPointwiseEquivalence`) follows from the Joyal special
outer horn theorem (`hasAllSpecialLeftHornFillers_direct`) together with the parameterized
extension property (`intervalRestriction_mem_monomorphisms_rlp_of_specialLeftHornFillers`),
which lifts the transposed map `K ⟶ equivalenceEdgeInternalHom Q` to a coherent family of
free-living equivalences `K ⟶ ihom (nerve EquivalenceInterval) Q`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity

open CategoryTheory CategoryTheory.MonoidalClosed Opposite Simplicial
open scoped Bicategory MonoidalCategory MonoidalClosed

/-- Pointwise detection of equivalence edges in an internal-Hom quasicategory: an edge in
`ihom K Q` whose evaluation at every vertex `x : K.obj _⦋0⦌` is an equivalence in `Q` is
itself an equivalence in `ihom K Q`. -/
theorem internalHomPointwiseEquivalence :
    InternalHomPointwiseEquivalenceContract.{u} :=
  internalHomPointwiseEquivalenceContract.{u}

/-- Evaluating an equivalence edge in `ihom K Q` at any vertex `x : K.obj _⦋0⦌` produces an
equivalence edge in `Q`. -/
theorem internalHomEdgeApp_isEquivalence
    {K Q : SSet.QCat.{u}} {f g : K ⟶ Q}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)))
    (he : EdgeIsEquivalence e) (x : K.obj _⦋0⦌) :
    EdgeIsEquivalence (internalHomEdgeApp e x) :=
  (he.map (internalHomEvaluationAtVertex K.obj Q.obj x)).castEndpoints
    (internalHomEvaluationAtVertex_vertex f x).symm
    (internalHomEvaluationAtVertex_vertex g x).symm

/-- An edge in a functor quasicategory `ihom K Q` is an equivalence if and only if its
evaluation at every vertex `x : K.obj _⦋0⦌` is an equivalence in `Q`. -/
theorem internalHomEdge_isEquivalence_iff_pointwise
    {K Q : SSet.QCat.{u}} {f g : K ⟶ Q}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' g.hom))) :
    EdgeIsEquivalence e ↔
      ∀ x : K.obj _⦋0⦌, EdgeIsEquivalence (internalHomEdgeApp e x) :=
  ⟨fun he x ↦ internalHomEdgeApp_isEquivalence e he x,
   fun h ↦ internalHomPointwiseEquivalence e h⟩

/-- Promote a pointwise equivalence edge in `ihom K Q` to an invertible `2`-cell in the
quasicategory bicategory. -/
noncomputable def twoIsoOfInternalHomPointwiseEquivalence
    {K Q : SSet.QCat.{u}} {f g : K ⟶ Q}
    (e : SSet.Edge
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' f.hom))
      (SSet.unitHomEquiv ((ihom K.obj).obj Q.obj) (MonoidalClosed.curry' g.hom)))
    (he : ∀ x : K.obj _⦋0⦌, EdgeIsEquivalence (internalHomEdgeApp e x)) :
    letI : Category (K ⟶ Q) := SSet.QCat.bicategory.homCategory K Q
    f ≅ g :=
  twoIsoOfInternalHomEquivalenceEdge e (internalHomPointwiseEquivalence e he)

end LeanLCAExactChallenge.Infinity
