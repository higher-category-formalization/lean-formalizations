module

public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Kan fibrations of fixed-source edge cones

The actual edge cone restriction to its last vertex is a right fibration
over a Kan mapping simplicial set, hence a Kan fibration. This uses the
right-fibration form of Lurie, *Higher Topos Theory*, Lemma 2.1.3.3.
-/

public section

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- Restriction of an actual fixed-source edge cone to the last vertex is a Kan fibration. -/
theorem fibration_rightMappingSpaceOverEdgeToTarget {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    Fibration (rightMappingSpaceOverEdgeToTarget x e) := by
  let : (rightMappingSpace x z).KanComplex := rightMappingSpace_kanComplex x z
  exact fibration_of_rightFibrations_of_kanComplex _ (rightFibrations_rightMappingSpaceOverEdgeToTarget x e)

end LeanFormalizations.Quasicategories
