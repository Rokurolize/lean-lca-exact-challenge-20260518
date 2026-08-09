/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.StableSquareCalculusConstruction
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-! # Gluing functor quasicategories along finite simplicial cell attachments -/

set_option autoImplicit false

noncomputable section

universe u

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalClosed

/-- Restriction of diagrams along an arbitrary map of simplicial-set shapes. -/
def functorQCatRestriction {K L : SSet.{u}} (f : K ⟶ L) (Q : SSet.QCat.{u}) :
    functorQCat L Q (canonicalFunctorQuasicategory L Q) ⟶
      functorQCat K Q (canonicalFunctorQuasicategory K Q) :=
  ObjectProperty.homMk ((MonoidalClosed.pre f).app Q.obj)

/-- Functor quasicategory for one of the four shapes in a cell attachment. -/
abbrev CellAttachmentFunctorQCat (K : SSet.{u}) (Q : SSet.QCat.{u}) : SSet.QCat.{u} :=
  functorQCat K Q (canonicalFunctorQuasicategory K Q)

/-- Previous skeleton in the attachment of the `d`-cells of a monomorphism. -/
abbrev CellAttachmentPreviousShape {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ) : SSet.{u} :=
  SSet.skeletonOfMono i d

/-- Next skeleton in the attachment of the `d`-cells of a monomorphism. -/
abbrev CellAttachmentNextShape {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ) : SSet.{u} :=
  SSet.skeletonOfMono i (d + 1)

/-- Coproduct of boundaries in the attachment of the `d`-cells. -/
abbrev CellAttachmentBoundaryShape {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ) : SSet.{u} :=
  SSet.relativeCellComplexOfMono.sigmaBoundary i d

/-- Coproduct of standard simplices in the attachment of the `d`-cells. -/
abbrev CellAttachmentCellShape {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ) : SSet.{u} :=
  SSet.relativeCellComplexOfMono.sigmaStdSimplex i d

/-- A finite simplicial set is reached after finitely many steps of its skeletal filtration. -/
theorem finiteSimplicialSet_exists_skeleton_eq_top
    (K : SSet.{u}) [K.Finite] :
    ∃ d : ℕ, K.skeleton d = ⊤ := by
  obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
  letI : K.HasDimensionLT d := hd
  refine ⟨d, (SSet.Subcomplex.eq_top_iff_of_hasDimensionLT (K.skeleton d) d).2 ?_⟩
  intro i hi x _
  exact K.mem_skeleton x hi

/-- The relative skeletal filtration of a monomorphism into a finite simplicial set also
terminates after finitely many steps. -/
theorem finiteSimplicialSet_exists_skeletonOfMono_eq_top
    {X Y : SSet.{u}} (i : X ⟶ Y) [Y.Finite] :
    ∃ d : ℕ, SSet.skeletonOfMono i d = ⊤ := by
  obtain ⟨d, hd⟩ := finiteSimplicialSet_exists_skeleton_eq_top Y
  refine ⟨d, ?_⟩
  change SSet.Subcomplex.range i ⊔ Y.skeleton d = ⊤
  rw [hd, sup_top_eq]

/-- Each skeletal stage of a finite simplicial set attaches only finitely many cells. -/
noncomputable instance finiteCellAttachmentCells
    {X Y : SSet.{u}} (i : X ⟶ Y) [Y.Finite] (d : ℕ) :
    Finite (SSet.relativeCellComplexOfMono.Cell i d) := by
  apply Finite.of_injective
    (fun c : SSet.relativeCellComplexOfMono.Cell i d ↦
      (⟨c.simplex, c.nonDegenerate⟩ : Y.nonDegenerate d))
  intro a b h
  apply SSet.relativeCellComplexOfMono.Cell.ext
  exact congrArg Subtype.val h

/-- Every previous relative skeleton of a finite target is finite. -/
noncomputable instance finiteCellAttachmentPreviousShape
    {X Y : SSet.{u}} (i : X ⟶ Y) [Y.Finite] (d : ℕ) :
    SSet.Finite (CellAttachmentPreviousShape i d) := by
  dsimp only [CellAttachmentPreviousShape, SSet.skeletonOfMono]
  infer_instance

/-- Every next relative skeleton of a finite target is finite. -/
noncomputable instance finiteCellAttachmentNextShape
    {X Y : SSet.{u}} (i : X ⟶ Y) [Y.Finite] (d : ℕ) :
    SSet.Finite (CellAttachmentNextShape i d) := by
  dsimp only [CellAttachmentNextShape, SSet.skeletonOfMono]
  infer_instance

/-- The finite coproduct of boundaries occurring in one finite skeletal attachment is finite. -/
noncomputable instance finiteCellAttachmentBoundaryShape
    {X Y : SSet.{u}} (i : X ⟶ Y) [Y.Finite] (d : ℕ) :
    SSet.Finite (CellAttachmentBoundaryShape i d) := by
  dsimp only [CellAttachmentBoundaryShape,
    SSet.relativeCellComplexOfMono.sigmaBoundary]
  infer_instance

/-- The finite coproduct of simplices occurring in one finite skeletal attachment is finite. -/
noncomputable instance finiteCellAttachmentCellShape
    {X Y : SSet.{u}} (i : X ⟶ Y) [Y.Finite] (d : ℕ) :
    SSet.Finite (CellAttachmentCellShape i d) := by
  dsimp only [CellAttachmentCellShape,
    SSet.relativeCellComplexOfMono.sigmaStdSimplex]
  infer_instance

/-- Restrict a diagram on the next skeleton to the previous skeleton. -/
def cellAttachmentToPrevious {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ)
    (Q : SSet.QCat.{u}) :
    CellAttachmentFunctorQCat (CellAttachmentNextShape i d) Q ⟶
      CellAttachmentFunctorQCat (CellAttachmentPreviousShape i d) Q :=
  functorQCatRestriction (SSet.relativeCellComplexOfMono.r i d) Q

/-- Restrict a diagram on the next skeleton to its newly attached cells. -/
def cellAttachmentToCells {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ)
    (Q : SSet.QCat.{u}) :
    CellAttachmentFunctorQCat (CellAttachmentNextShape i d) Q ⟶
      CellAttachmentFunctorQCat (CellAttachmentCellShape i d) Q :=
  functorQCatRestriction (SSet.relativeCellComplexOfMono.b i d) Q

/-- Restrict a previous-skeleton diagram to the attaching boundaries. -/
def cellAttachmentPreviousToBoundary {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ)
    (Q : SSet.QCat.{u}) :
    CellAttachmentFunctorQCat (CellAttachmentPreviousShape i d) Q ⟶
      CellAttachmentFunctorQCat (CellAttachmentBoundaryShape i d) Q :=
  functorQCatRestriction (SSet.relativeCellComplexOfMono.t i d) Q

/-- Restrict a cell diagram to its attaching boundaries. -/
def cellAttachmentCellsToBoundary {X Y : SSet.{u}} (i : X ⟶ Y) (d : ℕ)
    (Q : SSet.QCat.{u}) :
    CellAttachmentFunctorQCat (CellAttachmentCellShape i d) Q ⟶
      CellAttachmentFunctorQCat (CellAttachmentBoundaryShape i d) Q :=
  functorQCatRestriction (SSet.relativeCellComplexOfMono.l i d) Q

/-- Internal Hom turns a cell-attachment pushout into a pullback of functor quasicategories. -/
theorem cellAttachmentInternalHomIsPullback
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (d : ℕ) (Q : SSet.QCat.{u}) :
    IsPullback
      (cellAttachmentToPrevious i d Q)
      (cellAttachmentToCells i d Q)
      (cellAttachmentPreviousToBoundary i d Q)
      (cellAttachmentCellsToBoundary i d Q) := by
  apply IsPullback.of_map_of_faithful (ObjectProperty.ι SSet.Quasicategory)
  exact ((MonoidalClosed.internalHom.flip.obj Q.obj).map_isPullback
    (SSet.relativeCellComplexOfMono.isPushout i d).op).flip

end Infinity
end LeanLCAExactChallenge
