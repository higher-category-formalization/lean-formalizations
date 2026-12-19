module

import LeanFormalizations.Quasicategories.TrivialFibrationHomotopyCategoryObjects
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace SSet

private abbrev I := coherentIso.{0}
private noncomputable abbrev projection : (I ⨯ I) ⟶ I := prod.fst

-- The target has two vertices. Ask for the second one as an actual object,
-- rather than choosing any object in its isomorphism class.
example : ∃ z : (I ⨯ I).HomotopyCategory,
    (mapHomotopyCategory projection).obj z = HomotopyCategory.mk coherentIso.x₁ := by
  have hp : (monomorphisms SSet.{0}).rlp projection :=
    (monomorphisms SSet.{0}).rlp.of_isPullback
      (IsPullback.of_hasBinaryProduct' I I).flip coherentIso.rlp_terminal_from
  exact surjective_obj_mapHomotopyCategory_of_rlp_monomorphisms hp
    (HomotopyCategory.mk coherentIso.x₁)

#print axioms SSet.surjective_obj_mapHomotopyCategory_of_rlp_monomorphisms

end SSet
