module

public import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting

/-!
# Base change of relative colimits

In [HTT Proposition 4.3.1.5(4)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=280),
the relative colimit test from Definition 4.3.1.1 is the right lifting property
of the relative undercategory comparison against every monomorphism.
Postcompose a lifting problem for the joined pushout, solve it over the
original base, then use the Cartesian square to recover a lift over the
new base.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The monomorphism lifting test on the actual relative undercategory comparison
is preserved under a pullback of the ambient map. -/
theorem rlp_monomorphisms_joinExtensionsRelativeComparison_of_isPullback
    {K L X X' S S' : SSet.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S}
    {b : S' ⟶ S} (pull : IsPullback g f' f b) (k : K ⟶ L) (p : L ⟶ X')
    (h : (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k (p ≫ g) f)) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k p f') := by
  intro A B j hj
  let s := simplicialJoinBifunctor.map (k ×ₘ 𝟙 A)
  let t := simplicialJoinBifunctor.map (𝟙 K ×ₘ j)
  let left := simplicialJoinBifunctor.map (𝟙 L ×ₘ j)
  let right := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  have w : s ≫ left = t ≫ right := by
    dsimp only [s, t, left, right]
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  let v := pushout.desc left right w
  have hs : pushout.inl s t ≫ v = left := pushout.inl_desc _ _ _
  have ht : pushout.inr s t ≫ v = right := pushout.inr_desc _ _ _
  let po := IsPushout.of_hasPushout s t
  refine hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
    j k p f' po hs ht ?_
  intro top bottom sq hDiagram
  let over : CommSq (top ≫ g) v f (bottom ≫ b) := ⟨by
    rw [Category.assoc, pull.w, ← Category.assoc top, sq.w, Category.assoc]⟩
  have hOverDiagram : simplicialJoinInl L A ≫ pushout.inl s t ≫ (top ≫ g) = p ≫ g := by
    simpa only [Category.assoc] using congrArg (· ≫ g) hDiagram
  have comparisonLift : HasLiftingProperty j
      (joinExtensionsRelativeComparison k
        (simplicialJoinInl L A ≫ pushout.inl s t ≫ (top ≫ g)) f) := by
    rw [hOverDiagram]
    exact h j hj
  obtain ⟨lift⟩ := (hasLift_of_joinExtensionsRelativeComparison
    j k f po hs ht over comparisonLift).exists_lift
  refine CommSq.HasLift.mk' ⟨pull.lift lift.l bottom lift.fac_right, ?_, pull.lift_snd _ _ _⟩
  apply pull.hom_ext
  · rw [Category.assoc, pull.lift_fst]
    exact lift.fac_left
  · rw [Category.assoc, pull.lift_snd]
    exact sq.w.symm

/-- HTT Proposition 4.3.1.5(4). The pulled back map is an inner fibration, and a
cone whose image is an `f`-colimit is an `f'`-colimit. Both colimit tests are
on the literal relative undercategory comparison. -/
theorem relativeColimit_of_isPullback
    {K X X' S S' : SSet.{u}} {g : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S}
    {b : S' ⟶ S} (pull : IsPullback g f' f b) [SSet.InnerFibration f]
    (p : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ X')
    (h : (monomorphisms SSet.{u}).rlp
      (joinExtensionsRelativeComparison (simplicialJoinInl K Δ[0]) (p ≫ g) f)) :
    SSet.InnerFibration f' ∧
      (monomorphisms SSet.{u}).rlp
        (joinExtensionsRelativeComparison (simplicialJoinInl K Δ[0]) p f') :=
  ⟨(SSet.innerFibration_iff f').2 (SSet.innerFibrations.of_isPullback pull
      ((SSet.innerFibration_iff f).1 inferInstance)),
    rlp_monomorphisms_joinExtensionsRelativeComparison_of_isPullback pull _ p h⟩

end LeanFormalizations.Quasicategories
