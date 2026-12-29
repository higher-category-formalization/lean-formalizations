module

public import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
public import LeanFormalizations.Quasicategories.KanQuillenSliceModel

import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Weak categorical equivalences detected by restriction on cores

Cisinski, Theorem 3.6.8, compares restriction into every quasicategory
with the induced tests on the ordinary homotopy categories and on the
actual equivalence cores. A weak homotopy equivalence of Kan cores has
a simplicial homotopy inverse, so it induces a bijection on their
isomorphism classes and hence on those of the function quasicategories.
-/

public section

open CategoryTheory MonoidalClosed
open LeanFormalizations.Quasicategories

universe u

namespace SSet

/-- Restriction into every quasicategory detects categorical equivalences
by the Kan–Quillen weak homotopy equivalences of the actual equivalence cores. -/
theorem categoricalEquivalences_iff_weakHomotopyEquivalences_core_pre
    {A B : SSet.{u}} (f : A ⟶ B) :
    categoricalEquivalences f ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      KanQuillen.weakHomotopyEquivalences (equivalenceCoreMap ((pre f).app Q)) := by
  constructor
  · intro hf Q _
    let : (equivalenceCore ((ihom A).obj Q) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom B).obj Q) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        ((categoricalEquivalences_iff_pre f).1 hf Q))
  · intro h Q _
    let : (equivalenceCore ((ihom A).obj Q) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom B).obj Q) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    have hInv := (isIso_toKanHomotopyCategory_map_iff_of_kan
      (equivalenceCoreMap ((pre f).app Q))).1 (h Q)
    exact bijective_hoIsoClasses_of_bijective_equivalenceCoreMap _
      (bijective_hoIsoClasses_of_kanHomotopyInverse hInv)

/-- Cisinski 3.6.8. Weak categorical equivalence of an arbitrary simplicial
map is equivalent to each of the three universal restriction tests. -/
theorem categoricalEquivalences_restriction_criteria {A B : SSet.{u}} (f : A ⟶ B) :
    (categoricalEquivalences f ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      categoricalEquivalences ((pre f).app Q)) ∧
    (categoricalEquivalences f ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence) ∧
    (categoricalEquivalences f ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      KanQuillen.weakHomotopyEquivalences (equivalenceCoreMap ((pre f).app Q))) :=
  ⟨categoricalEquivalences_iff_pre f, categoricalEquivalences_iff_isEquivalence_hoFunctor_pre f,
    categoricalEquivalences_iff_weakHomotopyEquivalences_core_pre f⟩

end SSet
