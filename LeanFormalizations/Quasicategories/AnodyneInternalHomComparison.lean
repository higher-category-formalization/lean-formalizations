module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

public section

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits
open MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.Cisinski317

/-- Cisinski 3.1.7: the actual comparison from Hom(L,X) to
Hom(K,X) ×_{Hom(K,Y)} Hom(L,Y) lifts against every monomorphism.
The given pullback is arbitrary; no fibrancy assumption on X or Y. -/
theorem rlp_monomorphisms_internalHomComparison_of_anodyne
    {K L X Y : SSet.{u}} {i : K ⟶ L} (hi : anodyneExtensions i)
    {p : X ⟶ Y} [Fibration p]
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (monomorphisms SSet.{u}).rlp sq.π := by
  intro C D j hj
  let : Mono j := hj
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff po sq]
  exact SSet.anodyneExtensions_pushoutObjObjι' po hi p (by
    rw [← HomotopicalAlgebra.fibration_iff]
    infer_instance)

/-- In particular the statement holds for the literal chosen pullback and
the canonical pair of precomposition and postcomposition maps. -/
theorem rlp_monomorphisms_canonicalInternalHomComparison_of_anodyne
    {K L X Y : SSet.{u}} {i : K ⟶ L} (hi : anodyneExtensions i)
    {p : X ⟶ Y} [Fibration p] :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift ((pre i).app X) ((ihom L).map p)
        (MonoidalClosed.pre_comm_ihom_map i p)) :=
  rlp_monomorphisms_internalHomComparison_of_anodyne hi
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p)

end LeanFormalizations.Quasicategories.Cisinski317
