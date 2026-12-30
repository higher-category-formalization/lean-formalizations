module

public import RiehlVerity.InfinityCosmos.InitialElementCriterion

/-!
# Left adjoints preserve initial elements and right adjoints preserve terminal elements

Riehl–Verity, Elements of ∞-Category Theory, Exercise 2.2.ii.
The actual chosen terminal arrows have strict uniqueness on 1-cells,
as in the homotopy 2-category of an ∞-cosmos. Both images are the
literal composites with the given adjoints.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory Limits SimplicialCategory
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

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

universe v u

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T A B : C}
    (hT : IsTerminal T) {l : of A ⟶ of B} {r : of B ⟶ of A}
    {i : of T ⟶ of A} {j : of T ⟶ of B}

/-- RV 2.2.ii for the native initial-element predicate from Definition 2.2.1. -/
theorem isInitialElement_mapLeftAdjoint (adj : l ⊣ r) (hi : IsInitialElement hT i) :
    IsInitialElement hT (i ≫ l) := by
  let _ : Subsingleton (of B ⟶ of T) := ⟨fun f g => hT.hom_ext f g⟩
  unfold IsInitialElement at hi ⊢
  exact LeanFormalizations.CategoryTheory.isInitialElement_mapLeftAdjoint adj hi

/-- RV 2.2.ii for the native terminal-element predicate from Definition 2.2.1. -/
theorem isTerminalElement_mapRightAdjoint (adj : l ⊣ r) (hj : IsTerminalElement hT j) :
    IsTerminalElement hT (j ≫ r) := by
  let _ : Subsingleton (of A ⟶ of T) := ⟨fun f g => hT.hom_ext f g⟩
  unfold IsTerminalElement at hj ⊢
  exact LeanFormalizations.CategoryTheory.isTerminalElement_mapRightAdjoint adj hj

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
