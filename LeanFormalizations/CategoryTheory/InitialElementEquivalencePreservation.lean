module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Initial elements are preserved by equivalences

Riehl–Verity, Elements of ∞-Category Theory, Lemma 2.2.7.
The actual terminal arrows are fixed. Their strict uniqueness on 1-cells
(as for the chosen terminal object of an ∞-cosmos) identifies the right
adjoint of each composite with the terminal arrow of its target.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

namespace LeanFormalizations.CategoryTheory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
  {a b t : B} {terminalA : a ⟶ t} {terminalB : b ⟶ t}
  {i : t ⟶ a} {j : t ⟶ b}

/-- The actual image of a supplied initial element under the given
equivalence, with the specified right adjoint equal to the terminal arrow. -/
def initialImageAdjunction [Subsingleton (b ⟶ t)]
    (e : Bicategory.Equivalence a b) (ai : i ⊣ terminalA) :
    i ≫ e.hom ⊣ terminalB := by
  have h : e.inv ≫ terminalA = terminalB := Subsingleton.elim _ _
  rw [← h]
  exact ai.comp e.adj

/-- The actual inverse image under the inverse equivalence. The reverse
adjunction is obtained by adjointification of the given inverse data. -/
def initialInverseImageAdjunction [Subsingleton (a ⟶ t)]
    (e : Bicategory.Equivalence a b) (aj : j ⊣ terminalB) :
    j ≫ e.inv ⊣ terminalA := by
  have h : e.hom ≫ terminalB = terminalA := Subsingleton.elim _ _
  rw [← h]
  exact aj.comp
    (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm).adj

/-- Any other initial element of the target is isomorphic to the actual
image of the supplied initial element. -/
def initialImageComparison [Subsingleton (b ⟶ t)]
    (e : Bicategory.Equivalence a b) (ai : i ⊣ terminalA) (aj : j ⊣ terminalB) :
    i ≫ e.hom ≅ j :=
  (conjugateIsoEquiv aj (initialImageAdjunction e ai)).symm (Iso.refl terminalB)

/-- Likewise for any other initial element of the source. -/
def initialInverseImageComparison [Subsingleton (a ⟶ t)]
    (e : Bicategory.Equivalence a b) (ai : i ⊣ terminalA) (aj : j ⊣ terminalB) :
    j ≫ e.inv ≅ i :=
  (conjugateIsoEquiv ai (initialInverseImageAdjunction e aj)).symm
    (Iso.refl terminalA)

/-- Existence of an initial element is invariant under the specified
equivalence: each direction uses its actual image arrow. -/
theorem hasInitialElement_iff_equivalence [Subsingleton (a ⟶ t)]
    [Subsingleton (b ⟶ t)] (e : Bicategory.Equivalence a b) :
    (∃ i : t ⟶ a, Nonempty (i ⊣ terminalA)) ↔
      (∃ j : t ⟶ b, Nonempty (j ⊣ terminalB)) := by
  constructor
  · rintro ⟨i, ⟨ai⟩⟩
    exact ⟨i ≫ e.hom, ⟨initialImageAdjunction e ai⟩⟩
  · rintro ⟨j, ⟨aj⟩⟩
    exact ⟨j ≫ e.inv, ⟨initialInverseImageAdjunction e aj⟩⟩

/-- The same equivalence-invariance starting with the supplied raw inverse
isomorphisms; no triangle equations on those original cells are assumed. -/
theorem hasInitialElement_iff_rawEquivalence [Subsingleton (a ⟶ t)]
    [Subsingleton (b ⟶ t)] {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (∃ i : t ⟶ a, Nonempty (i ⊣ terminalA)) ↔
      (∃ j : t ⟶ b, Nonempty (j ⊣ terminalB)) :=
  hasInitialElement_iff_equivalence (Bicategory.Equivalence.mkOfAdjointifyCounit η ε)

end LeanFormalizations.CategoryTheory

end
