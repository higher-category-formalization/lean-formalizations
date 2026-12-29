module

public import LeanFormalizations.Quasicategories.CategoricalRestrictionCoreCriterion

import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCriterion
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Categorical equivalences detected by postcomposition on cores

Cisinski, Theorem 3.6.9. A map between quasicategories is a categorical
equivalence if and only if each of its postcomposition maps is a
categorical equivalence, induces an equivalence of ordinary homotopy
categories, or induces a weak homotopy equivalence of equivalence cores.
All tests use the actual internal Homs with arbitrary simplicial source.
-/

public section

open CategoryTheory MonoidalClosed
open LeanFormalizations.Quasicategories

universe u

namespace SSet

/-- The core test for all postcomposition maps detects categorical
equivalences between quasicategories. -/
theorem categoricalEquivalences_iff_weakHomotopyEquivalences_core_ihom
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    categoricalEquivalences f ↔ ∀ A : SSet.{u},
      KanQuillen.weakHomotopyEquivalences (equivalenceCoreMap ((ihom A).map f)) := by
  constructor
  · intro hf A
    let : (equivalenceCore ((ihom A).obj X) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom A).obj Y) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hf.ihom_map A))
  · intro h
    apply (categoricalEquivalences_iff_postcomposition f).2
    intro A
    let : (equivalenceCore ((ihom A).obj X) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    let : (equivalenceCore ((ihom A).obj Y) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
    have hInv := (isIso_toKanHomotopyCategory_map_iff_of_kan
      (equivalenceCoreMap ((ihom A).map f))).1 (h A)
    exact bijective_hoIsoClasses_of_bijective_equivalenceCoreMap _
      (bijective_hoIsoClasses_of_kanHomotopyInverse hInv)

/-- Cisinski 3.6.9. A functor between quasicategories is an equivalence
exactly when it passes any one of the three universal postcomposition tests. -/
theorem categoricalEquivalences_postcomposition_criteria {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    (categoricalEquivalences f ↔ ∀ A : SSet.{u}, categoricalEquivalences ((ihom A).map f)) ∧
    (categoricalEquivalences f ↔ ∀ A : SSet.{u},
      (hoFunctor.map ((ihom A).map f)).toFunctor.IsEquivalence) ∧
    (categoricalEquivalences f ↔ ∀ A : SSet.{u},
      KanQuillen.weakHomotopyEquivalences (equivalenceCoreMap ((ihom A).map f))) := by
  refine ⟨?_, categoricalEquivalences_iff_isEquivalence_hoFunctor_ihom f,
    categoricalEquivalences_iff_weakHomotopyEquivalences_core_ihom f⟩
  exact ⟨fun hf A ↦ hf.ihom_map A,
    fun h ↦ (categoricalEquivalences_iff_isEquivalence_hoFunctor_ihom f).2
      (fun A ↦ isEquivalence_hoFunctor_map_of_categoricalEquivalences (h A))⟩

end SSet
