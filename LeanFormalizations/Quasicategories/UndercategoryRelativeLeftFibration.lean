module

public import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
public import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
public import LeanFormalizations.Quasicategories.LeftRightFibrations

/-!
# Left fibrations of relative undercategories

The first assertion of HTT Proposition 2.1.2.1 follows from the
inner-anodyne joined inclusion and the relative undercategory lifting transfer.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The relative undercategory comparison of HTT Proposition 2.1.2.1 is a
left fibration over an inner fibration. -/
theorem leftFibrations_joinExtensionsRelativeComparison {K L X Y : SSet.{u}}
    (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    leftFibrations (joinExtensionsRelativeComparison k p q) := by
  rintro _ _ _ @⟨n, i, hi⟩
  let H : SSet.{u} := Λ[n + 1, i]
  let D : SSet.{u} := Δ[n + 1]
  let j : H ⟶ D := (SSet.horn (n + 1) i).ι
  let f := simplicialJoinBifunctor.map (k ×ₘ 𝟙 H)
  let g := simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let a := simplicialJoinBifunctor.map (𝟙 L ×ₘ j)
  let b := simplicialJoinBifunctor.map (k ×ₘ 𝟙 D)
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
    innerAnodyneExtensions_of_isPushout_join_leftHorn k i hi po.flip ht hs
  exact hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout j k p q po hs ht hv
end LeanFormalizations.Quasicategories
