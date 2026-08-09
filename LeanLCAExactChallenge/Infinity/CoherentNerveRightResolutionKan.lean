/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.CoherentNerveRightResolutionEquivalence

/-! # Kan structure on the right-resolution singular complex

The exact resolution presentation identifies the generalized singular complex with the right
mapping space of the coherent nerve.  When the enriched mapping objects are Kan, the coherent
nerve is a quasicategory and its right mapping spaces are Kan.  This transfers the Kan structure
to the generalized singular presentation used by the comparison map.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison

open CategoryTheory HomotopicalAlgebra Opposite Simplicial

variable (C : Type u) [Category.{u} C] [CategoryTheory.SimplicialCategory C]
  [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]

open SSet.modelCategoryQuillen in
/-- The generalized singular presentation of a coherent right mapping space is Kan. -/
noncomputable instance rightResolutionGeneralizedSingular_kanComplex (X Y : C) :
    SSet.KanComplex
      (generalizedSingular rightResolutionCosimplicial (X ⟶[SSet] Y)) := by
  letI : SSet.Quasicategory (CategoryTheory.SimplicialNerve C) :=
    CoherentNervePathFiltration.simplicialNerve_quasicategory C
  letI : SSet.KanComplex
      (rightMappingSpace (CategoryTheory.SimplicialNerve C)
        (coherentNerveVertex C X) (coherentNerveVertex C Y)) := inferInstance
  exact isFibrant_of_fibration (rightMappingSpaceResolutionIso C).inv

end LeanLCAExactChallenge.Infinity.CoherentNerveMappingComparison
