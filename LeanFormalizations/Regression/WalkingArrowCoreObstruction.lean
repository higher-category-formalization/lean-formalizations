module

import LeanFormalizations.Quasicategories.WalkingArrowCoreObstruction

open CategoryTheory Opposite
open scoped Simplicial

namespace SSet

-- The actual core inclusion has no right inverse, tested at the two distinct vertices.
example :
    ¬ ∃ r : nerve (Fin 2) ⟶ (equivalenceCore (nerve (Fin 2)) : SSet.{0}),
      r ≫ (equivalenceCore (nerve (Fin 2))).ι = 𝟙 (nerve (Fin 2)) := by
  rintro ⟨r, h⟩
  apply not_exists_walkingArrowCoreMap_fixingEndpoints
  exact ⟨r,
    congrArg (fun f : nerve (Fin 2) ⟶ nerve (Fin 2) =>
      f.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2))) h,
    congrArg (fun f : nerve (Fin 2) ⟶ nerve (Fin 2) =>
      f.app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2))) h⟩

#print axioms SSet.not_exists_walkingArrowCoreMap_fixingEndpoints

end SSet
