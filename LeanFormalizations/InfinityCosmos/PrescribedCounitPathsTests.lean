module

import LeanFormalizations.InfinityCosmos.PrescribedCounitPaths
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Test both directions, the component obstruction and inhabited triangle
choices at the walking arrow. The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.PrescribedCounitPathsTests

open InfinityCosmos HomotopyTwoCategory Quasicategories AdjunctionTriangles
open ContractibleLegPaths UnitChoices

universe v u

noncomputable section

section
variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]
  (s : (eligibleUnitRepresentatives f g : SSet) ⟶ obj f g)
  (hs : s ≫ unit f g = 𝟙 _)
  (x : (eligibleUnitRepresentatives f g : SSet) _⦋0⦌)
  (y : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌)

local notation "η" => edge f g (pt x)
local notation "ε" => counitEdge f g (pt y)
local notation "t" => s ≫ toCounit f g
local notation "z" => NatTrans.app (t) _ x
local notation "e" => counitEdge f g (pt z)

local notation "D" => cylinderMappingFiber z y
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε

include hs in
theorem criterion :
    ∃ (l : L ⟶ D) (r : R ⟶ D),
      ∀ (α : RightFiller f g η ε) (β : LeftFiller f g η ε),
        Nonempty ((tetrahedra f g η ε α β) _⦋0⦌) ↔
          Nonempty ((D).Edge (r.app _ (rightVertexEquiv f g η ε α))
            (l.app _ (leftVertexEquiv f g η ε β))) := by
  obtain ⟨l, r, _, _, h⟩ := FiniteStage.selected_prescribed_paths f g s hs x y
  refine ⟨l, r, fun α β ↦ ?_⟩
  obtain ⟨m, k, _, _⟩ := h α β
  exact ⟨fun ⟨u⟩ ↦ ⟨cylinderMappingFiberVertexEquiv _ _ (m.app _ u)⟩,
    fun ⟨v⟩ ↦ ⟨k.app _ ((cylinderMappingFiberVertexEquiv _ _).symm v)⟩⟩

include hs in
theorem obstruction :
    ∃ (l : L ⟶ D) (r : R ⟶ D),
      ∀ (α : RightFiller f g η ε) (β : LeftFiller f g η ε),
        π₀.mk (r.app _ (rightVertexEquiv f g η ε α)) ≠
          π₀.mk (l.app _ (leftVertexEquiv f g η ε β)) →
        ¬ Nonempty ((tetrahedra f g η ε α β) _⦋0⦌) := by
  obtain ⟨l, r, h⟩ := criterion f g s hs x y
  exact ⟨l, r, fun α β ne v ↦ ne (π₀.sound ((h α β).mp v).some)⟩

end

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (w : (eligibleCounitRepresentatives i i : SSet) _⦋0⦌)
      (a b : (cylinderMappingFiber w w) _⦋0⦌),
      Nonempty (Δ[1] ⟶ cylinderMappingFiber a b) := by
  obtain ⟨α, β, _, _, h⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨w, j, _, r, _, hj, _, _, hr, _⟩ := FiniteStage.diagonal i i _ _ α β
  let := eligibleCounitRepresentatives_kanComplex i i
  let := cylinderMappingFiber_kanComplex w w
  obtain ⟨_, m, _⟩ := FiniteStage.prescribed_paths i i _ _ α β j hj r hr
  exact ⟨w, _, _, ⟨SSet.const h.some ≫ m⟩⟩

end

end LeanFormalizations.PrescribedCounitPathsTests
