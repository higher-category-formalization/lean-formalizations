module

public import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Trivial fibrations of relative overcategories

A monomorphic restriction over a trivial Kan fibration induces a trivial Kan
fibration on the actual relative overcategory comparison. The joined pushout
comparison is a monomorphism, so the ambient map has the required lift.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- Over a trivial Kan fibration, the relative overcategory comparison for a
monomorphic diagram restriction lifts against every monomorphism. -/
theorem rlp_monomorphisms_leftJoinExtensionsRelativeComparison_of_rlp_monomorphisms
    {K L X Y : SSet.{u}} (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y)
    (hq : (monomorphisms SSet.{u}).rlp q) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeComparison k p q) := by
  intro A B j hj
  let : Mono j := hj
  let sq := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) j k
  exact hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout j k p q
    sq.isPushout.flip sq.inr_ι sq.inl_ι
    (hq sq.ι (mono_of_isPushout_join j k sq.isPushout.flip sq.inr_ι sq.inl_ι))

end LeanFormalizations.Quasicategories
