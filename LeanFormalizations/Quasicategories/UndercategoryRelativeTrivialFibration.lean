module

public import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
public import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Trivial fibrations of relative undercategories

The right-anodyne restriction case of HTT Proposition 2.1.2.5 follows by
testing the relative comparison against arbitrary simplicial monomorphisms.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- An inner fibration and a right-anodyne restriction give a relative
undercategory comparison with the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_joinExtensionsRelativeComparison_of_rightAnodyne
    {K L X Y : SSet.{u}} (k : K ⟶ L) (hk : rightAnodyneExtensions k)
    (p : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k p q) := by
  intro A B j hj
  let : Mono j := hj
  let f := simplicialJoinBifunctor.map (k ×ₘ 𝟙 A)
  let g := simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let a := simplicialJoinBifunctor.map (𝟙 L ×ₘ j)
  let b := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  have w : f ≫ a = g ≫ b := by
    dsimp only [f, a, g, b]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  let v := pushout.desc a b w
  have hs : pushout.inl f g ≫ v = a := pushout.inl_desc _ _ _
  have ht : pushout.inr f g ≫ v = b := pushout.inr_desc _ _ _
  let po := IsPushout.of_hasPushout f g
  have hv : SSet.innerAnodyneExtensions v :=
    innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join k hk j po.flip ht hs
  exact hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout j k p q po hs ht hv

end LeanFormalizations.Quasicategories
