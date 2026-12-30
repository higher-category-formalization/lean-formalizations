module

import RiehlVerity.InfinityCosmos.InitialElementCriterion
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos

/-!
# Initial elements in the native homotopy 2-category

Test the two orientations at the unique map, the normalized-component
hypothesis, the unrestricted probe and the terminal quasicategory.
-/

open CategoryTheory Limits SimplicialCategory Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos.InitialElementCriterionTests

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T A : C}
    (K : InfinityCosmos C) (hT : IsTerminal T) (i : of T ⟶ of A)

example : IsTerminalElement hT i ↔ Nonempty (Bicategory.Adjunction (ofHom (hT.from A)) i) :=
  Iff.rfl

include K in
example (ε : ofHom (hT.from A) ≫ i ⟶ 𝟙 (of A)) [IsIso (initialComponent hT i ε)] :
    IsInitialElement hT i ∧ initialComponent hT i ε = 𝟙 i ∧
      ∃ a : Bicategory.Adjunction i (ofHom (hT.from A)), a.counit = ε := by
  have := (isIso_initialComponent_iff hT i ε).mp inferInstance
  obtain ⟨a, ha, _⟩ := initialAdjunctionOfComponent K hT i ε
  exact ⟨⟨a⟩, initialComponent_eq_id K hT i ε, a, ha⟩

include K in
example :
    Nonempty (Bicategory.Adjunction i (ofHom (hT.from A))) ↔
      ∀ (X : C) (f : of X ⟶ of A), ∃! _ : ofHom (hT.from X) ≫ i ⟶ f, True := by
  change IsInitialElement hT i ↔ _
  rw [isInitialElement_iff K hT i]
  constructor
  · intro h X f
    obtain ⟨u⟩ := h X f
    exact ⟨u.default, trivial, fun z _ ↦ u.uniq z⟩
  · intro h X f
    obtain ⟨z, _, hz⟩ := h X f
    exact ⟨⟨⟨z⟩, fun x ↦ hz x trivial⟩⟩

example {Q : SSet.QCat.{v}} (h : IsTerminal Q) :
    IsInitialElement h (𝟙 (of Q)) := by
  apply (isInitialElement_iff quasicategoryInfinityCosmos h _).mpr
  intro X f
  exact ⟨terminalTwoCellUnique quasicategoryInfinityCosmos h X _ _⟩

end LeanFormalizations.InfinityCosmos.InitialElementCriterionTests
