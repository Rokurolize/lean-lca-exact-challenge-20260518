/-
Copyright (c) 2026 Rokurolize. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rokurolize
-/

import LeanLCAExactChallenge.Infinity.MetrizableDGQuotientCommaExtensions
import LeanLCAExactChallenge.Infinity.StableEquivalenceTransferFull

/-!
# Bicartesian square recognition and simultaneous universal properties for `correctedQuotientDGQCat`

This file advances Stage 4 Obligation B toward `StableSquareRecognition` for
`correctedQuotientDGQCat`:

1. **Equivalence-edge invariance of essential images and (co)cartesian squares**: proves that in
   every quasicategory `Q`, equivalence edges are symmetric and transitive, that `InEssentialImage`,
   `IsPullbackSquare`, and `IsPushoutSquare` are invariant under equivalence edges, and packages
   `stableSquareRecognition_of_extensionBicartesian` and
   `stableSquareRecognition_of_extensionEssentialEquiv`.
2. **Simultaneous pullback/pushout universal properties for general cospan pullbacks**: lifts
   `correctedQuotientDGCospanPullbackEnrichedHom_isPullback` together with the shift adjunction
   `correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso` and
   `correctedQuotientDGMappingConeEnrichedHom_isPullback` across
   `correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence` to prove that for
   every strict cospan `X --f→ Z ←g-- Y` and test object `T`, the single object
   `dgCospanPullbackObject f g = Cone(biprod.desc f (-g))[-1]` simultaneously satisfies both the
   covariant (maps-in) path-pullback universal property and the contravariant (maps-out) shifted
   path-fiber universal property at both the enriched-Hom and `endpointFiber` levels.
3. **Corrected Drinfeld quotient `StableSquareRecognition` assembly**: packages
   `correctedQuotientDG_stableSquareRecognition_of_extensionBicartesian`.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
attribute [-instance] ULift.semiring

namespace LeanLCAExactChallenge
namespace Infinity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Opposite Simplicial
open scoped MonoidalCategory Bicategory Simplicial

universe u

/-! ### Part 1: Equivalence-edge invariance of essential images and (co)cartesian squares -/

section SquareRecognitionGeneral

/-- In any quasicategory `Q`, every equivalence edge `x ⟶ y` admits an inverse equivalence edge
`y ⟶ x`. -/
theorem edgeIsEquivalence_symm {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y : Q _⦋0⦌} {e : SSet.Edge x y} (he : EdgeIsEquivalence e) :
    ∃ e' : SSet.Edge y x, EdgeIsEquivalence e' := by
  let V := (SSet.truncation 2).obj Q
  have : V.Quasicategory₂ := inferInstance
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) := he
  let invHom : SSet.Truncated.HomotopyCategory.mk (V := V) y ⟶
      SSet.Truncated.HomotopyCategory.mk (V := V) x :=
    inv (SSet.Truncated.HomotopyCategory.homMk e.toTruncated)
  obtain ⟨e', he'⟩ := homotopyCategory_homMk_surjective_of_quasicategory (V := V) invHom
  refine ⟨SSet.Edge.ofTruncated e', ?_⟩
  change IsIso (SSet.Truncated.HomotopyCategory.homMk e')
  rw [he']
  infer_instance

/-- In any quasicategory `Q`, equivalence edges are transitive: `x ≃ y` and `y ≃ z` yield an
equivalence edge `x ≃ z`. -/
theorem edgeIsEquivalence_trans {Q : SSet.{u}} [SSet.Quasicategory Q]
    {x y z : Q _⦋0⦌} {e₁ : SSet.Edge x y} {e₂ : SSet.Edge y z}
    (h₁ : EdgeIsEquivalence e₁) (h₂ : EdgeIsEquivalence e₂) :
    ∃ e₃ : SSet.Edge x z, EdgeIsEquivalence e₃ := by
  let V := (SSet.truncation 2).obj Q
  have : V.Quasicategory₂ := inferInstance
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk e₁.toTruncated) := h₁
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk e₂.toTruncated) := h₂
  let compHom : SSet.Truncated.HomotopyCategory.mk (V := V) x ⟶
      SSet.Truncated.HomotopyCategory.mk (V := V) z :=
    SSet.Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk e₂.toTruncated
  obtain ⟨e₃, he₃⟩ := homotopyCategory_homMk_surjective_of_quasicategory (V := V) compHom
  refine ⟨SSet.Edge.ofTruncated e₃, ?_⟩
  change IsIso (SSet.Truncated.HomotopyCategory.homMk e₃)
  rw [he₃]
  infer_instance

/-- `InEssentialImage F` is closed under equivalence edges in the target quasicategory `Y`. -/
theorem inEssentialImage_of_edgeIsEquivalence {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    {y₁ y₂ : Y.obj _⦋0⦌} (h₁ : InEssentialImage F y₁)
    {e : SSet.Edge y₁ y₂} (he : EdgeIsEquivalence e) :
    InEssentialImage F y₂ := by
  have : SSet.Quasicategory Y.obj := Y.property
  obtain ⟨x, e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := edgeIsEquivalence_trans he₁ he
  exact ⟨x, e₂, he₂⟩

/-- `InEssentialImage F` is invariant under equivalence edges in the target quasicategory `Y`. -/
theorem inEssentialImage_iff_of_edgeIsEquivalence {X Y : SSet.QCat.{u}} (F : X ⟶ Y)
    {y₁ y₂ : Y.obj _⦋0⦌} {e : SSet.Edge y₁ y₂} (he : EdgeIsEquivalence e) :
    InEssentialImage F y₁ ↔ InEssentialImage F y₂ := by
  have : SSet.Quasicategory Y.obj := Y.property
  constructor
  · intro h₁
    exact inEssentialImage_of_edgeIsEquivalence F h₁ he
  · intro h₂
    obtain ⟨e', he'⟩ := edgeIsEquivalence_symm he
    exact inEssentialImage_of_edgeIsEquivalence F h₂ he'

/-- `IsPullbackSquare` is invariant under equivalence edges in `functorQCat SquareShape Q`. -/
theorem isPullbackSquare_iff_of_edgeIsEquivalence (Q : SSet.QCat.{u})
    (hSquare : SSet.Quasicategory ((ihom SquareShape).obj Q.obj))
    (hCorner : SSet.Quasicategory ((ihom PullbackCornerShape).obj Q.obj))
    (hAdj : Bicategory.IsLeftAdjoint (pullbackRestriction Q hSquare hCorner))
    {sq₁ sq₂ : (functorQCat SquareShape Q hSquare).obj _⦋0⦌}
    {e : SSet.Edge sq₁ sq₂} (he : EdgeIsEquivalence e) :
    IsPullbackSquare Q hSquare hCorner hAdj sq₁ ↔
      IsPullbackSquare Q hSquare hCorner hAdj sq₂ := by
  let _ := hAdj
  exact inEssentialImage_iff_of_edgeIsEquivalence
    (Bicategory.rightAdjoint (pullbackRestriction Q hSquare hCorner)) he

/-- `IsPushoutSquare` is invariant under equivalence edges in `functorQCat SquareShape Q`. -/
theorem isPushoutSquare_iff_of_edgeIsEquivalence (Q : SSet.QCat.{u})
    (hSquare : SSet.Quasicategory ((ihom SquareShape).obj Q.obj))
    (hCorner : SSet.Quasicategory ((ihom PushoutCornerShape).obj Q.obj))
    (hAdj : Bicategory.IsRightAdjoint (pushoutRestriction Q hSquare hCorner))
    {sq₁ sq₂ : (functorQCat SquareShape Q hSquare).obj _⦋0⦌}
    {e : SSet.Edge sq₁ sq₂} (he : EdgeIsEquivalence e) :
    IsPushoutSquare Q hSquare hCorner hAdj sq₁ ↔
      IsPushoutSquare Q hSquare hCorner hAdj sq₂ := by
  let _ := hAdj
  exact inEssentialImage_iff_of_edgeIsEquivalence
    (Bicategory.leftAdjoint (pushoutRestriction Q hSquare hCorner)) he

/-- **General `StableSquareRecognition` criterion**: given
`extensions : StableCornerExtensionData Q`,
it suffices to check that every square produced by `extensions.pullbackExtension` is a pushout
square and every square produced by `extensions.pushoutExtension` is a pullback square. -/
def stableSquareRecognition_of_extensionBicartesian {Q : SSet.QCat.{u}}
    (extensions : StableCornerExtensionData Q)
    (hPbToPo : ∀ c : (functorQCat PullbackCornerShape Q
        (canonicalFunctorQuasicategory PullbackCornerShape Q)).obj _⦋0⦌,
      IsPushoutSquare Q (canonicalFunctorQuasicategory SquareShape Q)
        (canonicalFunctorQuasicategory PushoutCornerShape Q)
        extensions.pushoutKanExtension
        (mapVertex extensions.pullbackExtension c))
    (hPoToPb : ∀ s : (functorQCat PushoutCornerShape Q
        (canonicalFunctorQuasicategory PushoutCornerShape Q)).obj _⦋0⦌,
      IsPullbackSquare Q (canonicalFunctorQuasicategory SquareShape Q)
        (canonicalFunctorQuasicategory PullbackCornerShape Q)
        extensions.pullbackKanExtension
        (mapVertex extensions.pushoutExtension s)) :
    StableSquareRecognition extensions := by
  apply StableSquareRecognition.ofBicartesian
  intro sq
  let _ := extensions.pullbackKanExtension
  let _ := extensions.pushoutKanExtension
  let iPb := bicategoryRightAdjointIso
    (Bicategory.Adjunction.ofIsLeftAdjoint
      (pullbackRestriction Q (canonicalFunctorQuasicategory SquareShape Q)
        (canonicalFunctorQuasicategory PullbackCornerShape Q)))
    extensions.pullbackAdjunction
  let iPo := bicategoryLeftAdjointIso
    (Bicategory.Adjunction.ofIsRightAdjoint
      (pushoutRestriction Q (canonicalFunctorQuasicategory SquareShape Q)
        (canonicalFunctorQuasicategory PushoutCornerShape Q)))
    extensions.pushoutAdjunction
  constructor
  · intro hpb
    have hpb' : InEssentialImage extensions.pullbackExtension sq :=
      (inEssentialImage_iff_of_iso iPb sq).1 hpb
    obtain ⟨c, e, he⟩ := hpb'
    have h1 : IsPushoutSquare Q (canonicalFunctorQuasicategory SquareShape Q)
        (canonicalFunctorQuasicategory PushoutCornerShape Q)
        extensions.pushoutKanExtension (mapVertex extensions.pullbackExtension c) := hPbToPo c
    exact (isPushoutSquare_iff_of_edgeIsEquivalence Q _ _ extensions.pushoutKanExtension he).1 h1
  · intro hpo
    have hpo' : InEssentialImage extensions.pushoutExtension sq :=
      (inEssentialImage_iff_of_iso iPo sq).1 hpo
    obtain ⟨s, e, he⟩ := hpo'
    have h2 : IsPullbackSquare Q (canonicalFunctorQuasicategory SquareShape Q)
        (canonicalFunctorQuasicategory PullbackCornerShape Q)
        extensions.pullbackKanExtension (mapVertex extensions.pushoutExtension s) := hPoToPb s
    exact (isPullbackSquare_iff_of_edgeIsEquivalence Q _ _ extensions.pullbackKanExtension he).1 h2

/-- Variant of `stableSquareRecognition_of_extensionBicartesian` where each extended corner square
is only required to be equivalent in `functorQCat SquareShape Q` to a known pushout (resp. pullback)
square. -/
def stableSquareRecognition_of_extensionEssentialEquiv {Q : SSet.QCat.{u}}
    (extensions : StableCornerExtensionData Q)
    (hPbToPo : ∀ c : (functorQCat PullbackCornerShape Q
        (canonicalFunctorQuasicategory PullbackCornerShape Q)).obj _⦋0⦌,
      ∃ sq : (functorQCat SquareShape Q
          (canonicalFunctorQuasicategory SquareShape Q)).obj _⦋0⦌,
        IsPushoutSquare Q (canonicalFunctorQuasicategory SquareShape Q)
          (canonicalFunctorQuasicategory PushoutCornerShape Q)
          extensions.pushoutKanExtension sq ∧
        ∃ e : SSet.Edge sq (mapVertex extensions.pullbackExtension c), EdgeIsEquivalence e)
    (hPoToPb : ∀ s : (functorQCat PushoutCornerShape Q
        (canonicalFunctorQuasicategory PushoutCornerShape Q)).obj _⦋0⦌,
      ∃ sq : (functorQCat SquareShape Q
          (canonicalFunctorQuasicategory SquareShape Q)).obj _⦋0⦌,
        IsPullbackSquare Q (canonicalFunctorQuasicategory SquareShape Q)
          (canonicalFunctorQuasicategory PullbackCornerShape Q)
          extensions.pullbackKanExtension sq ∧
        ∃ e : SSet.Edge sq (mapVertex extensions.pushoutExtension s), EdgeIsEquivalence e) :
    StableSquareRecognition extensions := by
  refine stableSquareRecognition_of_extensionBicartesian extensions ?_ ?_
  · intro c
    obtain ⟨sq, hsq, e, he⟩ := hPbToPo c
    exact (isPushoutSquare_iff_of_edgeIsEquivalence Q _ _ extensions.pushoutKanExtension he).1 hsq
  · intro s
    obtain ⟨sq, hsq, e, he⟩ := hPoToPb s
    exact (isPullbackSquare_iff_of_edgeIsEquivalence Q _ _ extensions.pullbackKanExtension he).1 hsq

end SquareRecognitionGeneral

/-! ### Part 2: Simultaneous universal properties for general cospan pullbacks -/

namespace MetrizableBoundedComplexes
namespace DrinfeldWord

local instance complexCategory_hasBinaryBiproducts_recognition :
    HasBinaryBiproducts ComplexCategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- **Enriched-Hom simultaneous pullback/pushout universal property for general cospan pullbacks**:
for every strict cospan `X --f→ Z ←g-- Y` and test object `T`, the single object
`dgCospanPullbackObject f g = Cone(biprod.desc f (-g))[-1]` simultaneously satisfies:
1. the covariant (maps-in) path-pullback universal property for `(f_*, g_*)`, and
2. the contravariant (maps-out) shifted path-fiber universal property for
   `(biprod.desc f (-g))* : Map(Z, T[+1]) ⟶ Map(X ⊞ Y, T[+1])`. -/
theorem correctedQuotientDGCospanPullback_simultaneousEnrichedUniversal
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback
      (correctedQuotientDGCospanPullbackPathPullbackFst T f g)
      (correctedQuotientDGCospanPullbackPathPullbackSnd T f g)
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientCospanPostcompositionEndpoints T f g))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPostcompositionPathEndpoints T Z)) ∧
    IsPullback
      ((correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso
          (dgMappingConeObject (dgCospanPullbackMorphism f g)) T).hom ≫
        correctedQuotientDGMappingConePathFiberFst
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g))
      ((correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso
          (dgMappingConeObject (dgCospanPullbackMorphism f g)) T).hom ≫
        correctedQuotientDGMappingConePathFiberSnd
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionZeroEndpoints
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g)))
      (quotientNonpositiveDoldKanSSetFunctor.map
        (quotientPrecompositionPathEndpoints
          (dgEnrichedShiftObject T 1) (Limits.biprod X Y))) := by
  refine ⟨correctedQuotientDGCospanPullbackEnrichedHom_isPullback T f g, ?_⟩
  exact (correctedQuotientDGMappingCocone_simultaneousFiberCofiber
    T (dgCospanPullbackMorphism f g)).2

/-- **Endpoint-fiber simultaneous pullback/pushout universal property for general cospan pullbacks
in `correctedQuotientDGQCat`**: lifts both halves of
`correctedQuotientDGCospanPullback_simultaneousEnrichedUniversal` across
`correctedQuotientDG_enrichedHom_endpointFiber_isBicategoricalEquivalence`. -/
theorem correctedQuotientDG_endpointFiber_cospanPullback_simultaneous
    (T : ComplexCategory) {X Y Z : ComplexCategory} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (∃ φ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject T)
        (correctedQuotientDGObject (dgCospanPullbackObject f g)) ⟶
      qcatOfEnrichedHomIso (correctedQuotientDGCospanPullbackPathPullbackEnrichedHomIso T f g),
      IsBicategoricalEquivalence φ) ∧
    (∃ ψ : coherentEndpointFiberQCat CorrectedQuotientDGSimplicialCategory
        (correctedQuotientDGObject (dgCospanPullbackObject f g))
        (correctedQuotientDGObject T) ⟶
      qcatOfEnrichedHomIso
        (correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso
            (dgMappingConeObject (dgCospanPullbackMorphism f g)) T ≪≫
          correctedQuotientDGMappingConePathFiberEnrichedHomIso
            (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g)),
      IsBicategoricalEquivalence ψ) :=
  ⟨correctedQuotientDG_endpointFiber_cospanPullback_isBicategoricalEquivalence T f g,
   coherentEndpointFiber_isBicategoricalEquivalence_of_enrichedHomIso
      (correctedQuotientDGShiftNegOneAdjunctionEnrichedHomIso
          (dgMappingConeObject (dgCospanPullbackMorphism f g)) T ≪≫
        correctedQuotientDGMappingConePathFiberEnrichedHomIso
          (dgEnrichedShiftObject T 1) (dgCospanPullbackMorphism f g))⟩

/-- Specialization of `stableSquareRecognition_of_extensionBicartesian` to
`correctedQuotientDGQCat`. -/
def correctedQuotientDG_stableSquareRecognition_of_extensionBicartesian
    (extensions : StableCornerExtensionData correctedQuotientDGQCat)
    (hPbToPo : ∀ c : (functorQCat PullbackCornerShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌,
      IsPushoutSquare correctedQuotientDGQCat
        (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat)
        extensions.pushoutKanExtension
        (mapVertex extensions.pullbackExtension c))
    (hPoToPb : ∀ s : (functorQCat PushoutCornerShape.{1} correctedQuotientDGQCat
        (canonicalFunctorQuasicategory PushoutCornerShape.{1} correctedQuotientDGQCat)).obj _⦋0⦌,
      IsPullbackSquare correctedQuotientDGQCat
        (canonicalFunctorQuasicategory SquareShape.{1} correctedQuotientDGQCat)
        (canonicalFunctorQuasicategory PullbackCornerShape.{1} correctedQuotientDGQCat)
        extensions.pullbackKanExtension
        (mapVertex extensions.pushoutExtension s)) :
    StableSquareRecognition extensions :=
  stableSquareRecognition_of_extensionBicartesian extensions hPbToPo hPoToPb

end DrinfeldWord
end MetrizableBoundedComplexes

end Infinity
end LeanLCAExactChallenge
