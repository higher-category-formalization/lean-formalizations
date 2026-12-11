module

public import LeanFormalizations.Quasicategories.JoinHornAnodyneExtensions
public import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting

/-!
# Left fibrations of relative overcategories

The second assertion of HTT Proposition 2.1.2.1 follows from the
left-anodyne joined inclusion when the ambient map is a left fibration.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The relative overcategory comparison of HTT Proposition 2.1.2.1 is a
left fibration over a left fibration. -/
theorem leftFibrations_leftJoinExtensionsRelativeComparison {K L X Y : SSet.{u}}
    (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y) (hq : leftFibrations q) :
    leftFibrations (leftJoinExtensionsRelativeComparison k p q) := by
  rintro _ _ _ @⟨n, i, _⟩
  let H : SSet.{u} := Λ[n + 1, i]
  let D : SSet.{u} := Δ[n + 1]
  let j : H ⟶ D := (SSet.horn (n + 1) i).ι
  let f := simplicialJoinBifunctor.map (𝟙 H ×ₘ k)
  let g := simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)
  let a := simplicialJoinBifunctor.map (j ×ₘ 𝟙 L)
  let b := simplicialJoinBifunctor.map (𝟙 D ×ₘ k)
  have w : f ≫ a = g ≫ b := by
    dsimp only [f, a, g, b]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map (Prod.ext
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  let v := pushout.desc a b w
  have hs : pushout.inl f g ≫ v = a := pushout.inl_desc _ _ _
  have ht : pushout.inr f g ≫ v = b := pushout.inr_desc _ _ _
  let po := IsPushout.of_hasPushout f g
  have hv : leftAnodyneExtensions v := leftAnodyneExtensions_of_isPushout_horn_join k i po hs ht
  exact hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout j k p q po hs ht (hv q hq)
end LeanFormalizations.Quasicategories
