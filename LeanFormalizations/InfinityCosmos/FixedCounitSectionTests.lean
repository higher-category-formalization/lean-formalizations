module

import LeanFormalizations.InfinityCosmos.FixedCounitSection
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check the orientation for every parameter and the right triangle for the
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.FixedCounitSectionTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

theorem parameters {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    (α : RightFiller f g η ε) (m : FixedCounit.Forward f g ε) (n : FixedCounit.Back f g η)
    (D : FixedCounit.SectionPasting f g η ε α m n) {T : SSet.{v}} (a : T ⟶ L g) :
    let H := a ▷ Δ[1] ≫ D.trace.homotopy.h
    SSet.ι₀ ≫ H = a ≫ n.map ≫ m.map ∧ SSet.ι₁ ≫ H = a ∧
    stdSimplex.δ 3 ▷ T ≫ Δ[3] ◁ a ≫ D.right =
      CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex ∧
    stdSimplex.δ 0 ▷ T ≫ Δ[3] ◁ a ≫ D.left = Δ[2] ◁ a ≫ FixedCounit.interchange f g ε 0 1 ∧
    stdSimplex.δ 0 ▷ T ≫ Δ[3] ◁ a ≫ D.right = Δ[2] ◁ a ≫ FixedCounit.interchange f g ε 1 0 := by
  dsimp only
  rw [ι₀_comp_assoc, ι₁_comp_assoc, SSet.Homotopy.h₀, SSet.Homotopy.h₁, Category.comp_id,
    ← whisker_exchange_assoc, D.right₃, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    ← whisker_exchange_assoc, D.left₀, ← whisker_exchange_assoc, D.right₀]
  trivial

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (m : FixedCounit.Forward i i (Identity.counit A))
      (n : FixedCounit.Back i i (Identity.unit A)),
      Nonempty (SSet.Homotopy (n.map ≫ m.map) (𝟙 (L i))) := by
  obtain ⟨m, n⟩ := FixedCounit.choices i i (Identity.unit A) (Identity.counit A)
  obtain ⟨α, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨m, n, FixedCounit.section_homotopy i i _ _ α m n⟩

end

end LeanFormalizations.FixedCounitSectionTests
