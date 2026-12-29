module

import RiehlVerity.InfinityCosmos.RightRepresentationSection

/-!
# Tests of the identity-induced adjunction

Check the unit seen after forgetting the slice. Apply native model comparisons
to the projection itself, without identifying its image with another comma object.
-/

open CategoryTheory Limits SimplicialCategory Bicategory

universe v u

namespace LeanFormalizations.RightRepresentationSectionTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
  (K : InfinityCosmos D) {A B : D} (f : A ⟶ B)

private theorem recovered_unit :
    let p := rightRepresentationOver K f
    ∃ (i : Slice.identity K A ⟶ p)
      (b : ofHom p.toIdentity ⊣ ofHom i),
      i ≫ p.toIdentity = 𝟙 (Slice.identity K A) ∧
      Arrow.mk ((p.ambientAdjunction b).unit ▷ ofHom (commaP0 K (𝟙 B) f)) =
        Arrow.mk (rightRepresentationCell K f) := by
  obtain ⟨s, b, _, _, _, _, he, hu⟩ := exists_rightRepresentationFiberedAdjunction K f
  let p := rightRepresentationOver K f
  refine ⟨p.ofSection s, b, p.ofSection_toIdentity s, ?_⟩
  have h := congrArg (fun d : ofHom p.projection ⊣ s.right ↦
    Arrow.mk (d.unit ▷ ofHom (commaP0 K (𝟙 B) f))) he
  exact h.trans hu

private theorem fibered : (rightRepresentationOver K f).HasFiberedTerminal := by
  obtain ⟨i, b, _⟩ := recovered_unit K f
  exact ⟨ofHom i, ⟨b⟩⟩

private theorem point (h : IsTerminal A) :
    ∃ i : of A ⟶ of (comma K (𝟙 B) f), i ≫ ofHom (commaP0 K (𝟙 B) f) = ofHom f ∧
      Nonempty (ofHom (h.from _) ⊣ i) := by
  obtain ⟨i, h₀, _, d⟩ := exists_terminalIdentityOfRightRepresentation K f h
  exact ⟨i, h₀, d⟩

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private theorem nerve {X Y : SSet.QCat.{u}} (g : X ⟶ Y) :
    let p := rightRepresentationOver quasicategoryInfinityCosmos g
    (Slice.mk (K := completeSegalSpaceInfinityCosmos) (coherentNerveOnQCat.map p.projection)
      (@coherentNerve_isReedyFibration_of_quasicategoryIsofibrations _ _ X.property _
        p.prop)).HasFiberedTerminal :=
  (coherentNerve_hasFiberedTerminal_iff _ (isofibration_rightRepresentationP1
    quasicategoryInfinityCosmos g)).mp (fibered _ g)

private theorem row {X Y : CompleteSegalSpace.{u}} (g : X ⟶ Y) :
    let p := rightRepresentationOver completeSegalSpaceInfinityCosmos g
    (Slice.mk (K := quasicategoryInfinityCosmos)
      (rowZeroOnCompleteSegalSpaces.map p.projection)
      (rowZeroOnCompleteSegalSpaces_map_quasicategoryIsofibrations _ p.prop)).HasFiberedTerminal :=
  (rowZero_hasFiberedTerminal_iff _ (isofibration_rightRepresentationP1
    completeSegalSpaceInfinityCosmos g)).mp (fibered _ g)

end LeanFormalizations.RightRepresentationSectionTests
