module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Left adjoints preserve initial elements and right adjoints preserve terminal elements

Riehl–Verity, Elements of ∞-Category Theory, Exercise 2.2.ii.
The actual chosen terminal arrows have strict uniqueness on 1-cells,
as in the homotopy 2-category of an ∞-cosmos. Both images are the
literal composites with the given adjoints.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace LeanFormalizations.CategoryTheory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {a b t : B} {terminalA : a ⟶ t} {terminalB : b ⟶ t}
  {l : a ⟶ b} {r : b ⟶ a} {i : t ⟶ a} {j : t ⟶ b}

/-- A given initial element is sent to its actual composite with the
given left adjoint. Identify the composite right adjoint with the
chosen terminal arrow by uniqueness. -/
def initialElement_mapLeftAdjoint [Subsingleton (b ⟶ t)]
    (adj : l ⊣ r) (ai : i ⊣ terminalA) : i ≫ l ⊣ terminalB := by
  have h : r ≫ terminalA = terminalB := Subsingleton.elim _ _
  rw [← h]
  exact ai.comp adj

/-- A given terminal element is sent to its actual composite with the
given right adjoint. Identify the composite left adjoint with the
chosen terminal arrow by uniqueness. -/
def terminalElement_mapRightAdjoint [Subsingleton (a ⟶ t)]
    (adj : l ⊣ r) (aj : terminalB ⊣ j) : terminalA ⊣ j ≫ r := by
  have h : l ≫ terminalB = terminalA := Subsingleton.elim _ _
  rw [← h]
  exact adj.comp aj

/-- Preservation of the initial adjunction predicate for the given
actual composite element. -/
theorem isInitialElement_mapLeftAdjoint [Subsingleton (b ⟶ t)]
    (adj : l ⊣ r) (hi : Nonempty (i ⊣ terminalA)) :
    Nonempty (i ≫ l ⊣ terminalB) := by
  obtain ⟨ai⟩ := hi
  exact ⟨initialElement_mapLeftAdjoint adj ai⟩

/-- Preservation of the terminal adjunction predicate for the given
actual composite element. -/
theorem isTerminalElement_mapRightAdjoint [Subsingleton (a ⟶ t)]
    (adj : l ⊣ r) (hj : Nonempty (terminalB ⊣ j)) :
    Nonempty (terminalA ⊣ j ≫ r) := by
  obtain ⟨aj⟩ := hj
  exact ⟨terminalElement_mapRightAdjoint adj aj⟩

end LeanFormalizations.CategoryTheory
