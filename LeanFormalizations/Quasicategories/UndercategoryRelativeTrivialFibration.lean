module

public import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
public import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
public import LeanFormalizations.Quasicategories.OvercategoryRelativeLeftFibration
public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Trivial fibrations of relative undercategories

The right-anodyne restriction case of HTT Proposition 2.1.2.5 follows by
testing the relative comparison against arbitrary simplicial monomorphisms.
The same argument applies to a Kan-anodyne restriction over a left fibration
and any monomorphic restriction over a trivial Kan fibration.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

private theorem rlp_monomorphisms_joinExtensionsRelativeComparison_of_pushout_lifting
    {K L X Y : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    (lift : ∀ {A B Q : SSet.{u}} (j : A ⟶ B) [Mono j]
      {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q},
      IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
        (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t →
      ∀ {v : Q ⟶ simplicialJoin L B},
        s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j) →
        t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) →
        HasLiftingProperty v q) :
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
  exact hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLiftingProperty
    j k p q po hs ht (lift j po hs ht)

/-- An inner fibration and a right-anodyne restriction give a relative
undercategory comparison with the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_joinExtensionsRelativeComparison_of_rightAnodyne
    {K L X Y : SSet.{u}} (k : K ⟶ L) (hk : rightAnodyneExtensions k)
    (p : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k p q) := by
  refine rlp_monomorphisms_joinExtensionsRelativeComparison_of_pushout_lifting k p q ?_
  intro A B Q j _ s t po v hs ht
  exact innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join k hk j po.flip ht hs
    q ((SSet.innerFibration_iff q).1 inferInstance)

/-- A left fibration and a Kan-anodyne restriction give a relative
undercategory comparison with the right lifting property against all monomorphisms. -/
theorem rlp_monomorphisms_joinExtensionsRelativeComparison_of_anodyne
    {K L X Y : SSet.{u}} (k : K ⟶ L) (hk : SSet.anodyneExtensions k)
    (p : L ⟶ X) (q : X ⟶ Y) (hq : leftFibrations q) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k p q) := by
  refine rlp_monomorphisms_joinExtensionsRelativeComparison_of_pushout_lifting k p q ?_
  intro A B Q j _ s t po v hs ht
  exact leftAnodyneExtensions_of_isPushout_join_of_anodyne k hk j po.flip ht hs q hq

/-- Over a trivial Kan fibration, the relative undercategory comparison for a
monomorphic diagram restriction lifts against every monomorphism. -/
theorem rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms
    {K L X Y : SSet.{u}} (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y)
    (hq : (monomorphisms SSet.{u}).rlp q) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k p q) := by
  refine rlp_monomorphisms_joinExtensionsRelativeComparison_of_pushout_lifting k p q ?_
  intro A B Q j _ s t po v hs ht
  exact hq v (mono_of_isPushout_join k j po.flip ht hs)

end LeanFormalizations.Quasicategories
