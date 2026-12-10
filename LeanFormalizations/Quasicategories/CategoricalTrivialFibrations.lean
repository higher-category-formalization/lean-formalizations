module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# Trivial fibrations for the categorical lifting classes

The boundary factorization and the retract argument identify the maps that are
both categorical fibrations and categorical equivalences.
-/

public section

open CategoryTheory CategoryTheory.MorphismProperty

universe u

namespace SSet

/-- A categorical fibration passes the categorical-equivalence test exactly when
it lifts against every simplicial monomorphism. -/
theorem categoricalFibrations_inf_categoricalEquivalences :
    categoricalFibrations.{u} ⊓ categoricalEquivalences = (monomorphisms SSet.{u}).rlp := by
  apply le_antisymm
  · intro A B p hp
    let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp p
    have hright := categoricalEquivalence_of_rlp_monomorphisms F.hp
    have hleft : categoricalEquivalences F.i :=
      categoricalEquivalences.of_postcomp F.i F.p hright (by rw [F.fac]; exact hp.2)
    have := hp.1 F.i (show categoricalAnodyneExtensions F.i from ⟨F.hi, hleft⟩)
    exact of_retract (RetractArrow.ofRightLiftingProperty F.fac) F.hp
  · intro A B p hp
    exact ⟨antitone_rlp inf_le_left p hp, categoricalEquivalence_of_rlp_monomorphisms hp⟩

end SSet
