module

import LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check the orientation for every parameter and the τ horn for the
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.AdjunctionTransposeHomotopyTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

theorem parameters {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    (β : LeftFiller f g η ε) (m : UnitChoice f g η) (n : CounitChoice f g ε)
    (D : CounitPasting f g η ε β m n) {T : SSet.{v}} (a : T ⟶ K f g) :
    let H := a ▷ Δ[1] ≫ D.trace.homotopy.h
    SSet.ι₀ ≫ H = a ≫ m.map ≫ n.map ∧ SSet.ι₁ ≫ H = a ∧
    stdSimplex.δ 3 ▷ T ≫ Δ[3] ◁ a ≫ D.right = CartesianMonoidalCategory.fst _ _ ≫
      SSet.yonedaEquiv.symm ((sHomComp Y X Y).app _
        ((Edge.CompStruct.idCompId (V Y X g)).simplex, β.simplex)) := by
  dsimp only
  rw [ι₀_comp_assoc, ι₁_comp_assoc, SSet.Homotopy.h₀, SSet.Homotopy.h₁, Category.comp_id,
    ← whisker_exchange_assoc, D.right₃, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    (tau_faces f g η ε β).1]
  trivial

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (m : UnitChoice i i (Identity.unit A)) (n : CounitChoice i i (Identity.counit A))
      (β : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (D : CounitPasting i i _ _ β m n),
      (horn 3 2).ι ≫ atVertex (vertex (Identity.counit A)) D.right =
        (tau i i _ _ β).diagram := by
  obtain ⟨m, n⟩ := choices i i (Identity.unit A) (Identity.counit A)
  obtain ⟨_, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨D⟩ := counit_pasting i i _ _ β m n
  exact ⟨m, n, β, D, at_counit_tau i i _ _ β m n D⟩

end

end LeanFormalizations.AdjunctionTransposeHomotopyTests
