module

import RiehlVerity.InfinityCosmos.CospanCollapses

/-! Test both surjections on the two generating morphisms of the actual
walking cospan, and consume all the hypotheses of B.5.1 together. -/

open CategoryTheory Limits Bicategory

namespace LeanFormalizations.CospanCollapsesTests

open InfinityCosmos.CospanCollapses

private theorem distinct : WalkingPair.left ≠ WalkingPair.right := by
  intro h
  cases h

theorem left :
    (collapse WalkingPair.left).map WalkingCospan.Hom.inl =
        eqToHom (tip_self WalkingPair.left) ≫ WidePullbackShape.Hom.term PUnit.unit ∧
    (collapse WalkingPair.left).map WalkingCospan.Hom.inr =
        eqToHom (tip_other WalkingPair.left distinct.symm) :=
  ⟨keeps _, collapses _ distinct.symm⟩

theorem right :
    (collapse WalkingPair.right).map WalkingCospan.Hom.inl =
        eqToHom (tip_other WalkingPair.right distinct) ∧
    (collapse WalkingPair.right).map WalkingCospan.Hom.inr =
        eqToHom (tip_self WalkingPair.right) ≫ WidePullbackShape.Hom.term PUnit.unit :=
  ⟨collapses _ distinct, keeps _⟩

theorem diagram (j : WalkingPair) :
    let k := (point WalkingCospan).toCatHom.op
    let l := (point Interval.{0}).toCatHom.op
    let f := (arm j).toCatHom.op
    let u := (collapse j).toCatHom.op
    let r := zero.{0}.toCatHom.op
    ∃ a : Bicategory.Adjunction f u, Nonempty (Bicategory.Adjunction l r) ∧
      k ≫ f = l ∧ l ≫ u = k ∧ k ◁ a.unit = 𝟙 k ∧ l ◁ a.counit = 𝟙 l :=
  ⟨collapseAdjunction j, ⟨pointAdjunction⟩, (triangles j).1, (triangles j).2,
    unit_under j, counit_under j⟩

theorem split (j : WalkingPair) :
    ∃ s : Interval.{0} ⥤ WalkingCospan, s ⋙ collapse j = 𝟭 _ :=
  ⟨arm j, section_collapse j⟩

end LeanFormalizations.CospanCollapsesTests
