module

import RiehlVerity.InfinityCosmos.FixedCounitEquivalence
import LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

/-!
# Fixed counits in the homotopy 2-category

Test both triangles at the input functors and the original counit,
including the case in which the initial triangle already fails.
-/

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.FixedCounitEquivalenceTests

open InfinityCosmos HomotopyTwoCategory MinimalAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    (η : 𝟙 (of X) ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 (of Y))

example : (adjointEquivalenceWithCounit η ε).hom = f ∧
    (adjointEquivalenceWithCounit η ε).inv = g ∧
    (adjointEquivalenceWithCounit η ε).counit = ε :=
  ⟨rfl, rfl, rfl⟩

example : ∃ i : 𝟙 (of X) ≅ f ≫ g,
    leftZigzagIso i ε = λ_ f ≪≫ (ρ_ f).symm ∧
    rightZigzagIso i ε = ρ_ g ≪≫ (λ_ g).symm :=
  let e := adjointEquivalenceWithCounit η ε
  ⟨e.unit, e.left_triangle, e.right_triangle⟩

example (bad : leftZigzagIso η ε ≠ λ_ f ≪≫ (ρ_ f).symm) :
    (adjointEquivalenceWithCounit η ε).unit ≠ η := by
  intro h
  apply bad
  rw [← h]
  exact (adjointEquivalenceWithCounit η ε).left_triangle

example (ι : 𝟙 (of X) ⟶ f ≫ g) (π : g ≫ f ⟶ 𝟙 (of Y))
    [IsIso (leftZigzag ι π)] [IsIso (rightZigzag ι π)] :
    ∃ a : Bicategory.Adjunction f g, a.counit = π :=
  (MinimalAdjunction.exists_adjunction_with_counit_iff π).mpr
    ⟨ι, inferInstance, inferInstance⟩

end LeanFormalizations.FixedCounitEquivalenceTests
