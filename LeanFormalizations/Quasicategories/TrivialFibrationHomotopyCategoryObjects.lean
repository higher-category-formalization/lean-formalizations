module

public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Literal object surjectivity for trivial fibrations

This is the surjectivity clause of Riehl–Verity, Exercise 1.1.ix,
*Elements of ∞-Category Theory*, printed p. 14.
The equivalence clause for quasicategories is separate.
-/

public section

open CategoryTheory MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

/-- Every object, not merely every isomorphism class, lifts along the
ordinary homotopy functor of a map with right lifting against all monos. -/
theorem surjective_obj_mapHomotopyCategory_of_rlp_monomorphisms
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    Function.Surjective (mapHomotopyCategory p).obj := by
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  intro y
  obtain ⟨v, rfl⟩ := (HomotopyCategory.objEquiv (X := Y)).symm.surjective y
  refine ⟨HomotopyCategory.mk (s.app (op ⦋0⦌) v), ?_⟩
  rw [mapHomotopyCategory_obj_mk]
  change HomotopyCategory.mk ((s ≫ p).app (op ⦋0⦌) v) = HomotopyCategory.mk v
  have h := congrArg (fun q : Y ⟶ Y => q.app (op ⦋0⦌) v) hs
  exact congrArg HomotopyCategory.mk h

end SSet
