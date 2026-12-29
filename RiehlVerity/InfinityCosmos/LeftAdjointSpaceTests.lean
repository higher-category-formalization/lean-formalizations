module

import RiehlVerity.InfinityCosmos.LeftAdjointSpace
import all RiehlVerity.InfinityCosmos.EligibleAdjunctionRepresentativesTests

/-!
# Tests of Definition 4.4.15

Use the point and walking arrow from `EligibleAdjunctionRepresentativesTests`.
A right adjoint to the inclusion of the final vertex would give a counit
pointing backwards at the initial vertex. The identity on the walking arrow
has a chosen adjunction, and its degenerate edge lies in the global space.

[Adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L87-L112)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno), Apache-2.0.
-/

open CategoryTheory Opposite SimplicialCategory SSet
open scoped Simplicial Bicategory

namespace LeanFormalizations.LeftAdjointSpaceTests

open InfinityCosmos HomotopyTwoCategory LeftAdjointSpace EligibleAdjunctionRepresentativesTests

private theorem final_vertex_excluded :
    (⟨(point, interval), homEquiv' point interval (pick y)⟩ : (arrows QCat.{0}) _⦋0⦌) ∉
      (space QCat.{0}).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨g, ⟨a⟩⟩ := (vertex_iff (C := QCat.{0}) (x := point) (y := interval)
    (show point ⟶ interval from pick y)).mp h
  apply noReverse
  have e : pick x ≫ g ≫ pick y = pick y := by
    rw [← Category.assoc, unique (pick x ≫ g), Category.id_comp]
  exact eqToHom e.symm ≫ (pick x ◁ a.counit) ≫ (Bicategory.rightUnitor (pick x)).hom

private theorem identity_vertex :
    (⟨(interval, interval), homEquiv' interval interval (𝟙 interval)⟩ :
      (arrows QCat.{0}) _⦋0⦌) ∈ (space QCat.{0}).obj (op ⦋0⦌) :=
  (vertex_iff _).mpr ⟨_, ⟨Bicategory.Adjunction.id (of interval)⟩⟩

private theorem identity_edge :
    (⟨(interval, interval), (sHom interval interval).σ 0
      (homEquiv' interval interval (𝟙 interval))⟩ : (arrows QCat.{0}) _⦋1⦌) ∈
        (space QCat.{0}).obj (op ⦋1⦌) :=
  (space QCat.{0}).map (SimplexCategory.σ 0).op identity_vertex

private theorem all_pairs : KanComplex (space QCat.{0} : SSet.{1}) := by
  let := qHom
  exact kan _

end LeanFormalizations.LeftAdjointSpaceTests
