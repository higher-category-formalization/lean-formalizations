module

import LeanFormalizations.InfinityCosmos.FinitePathDiagonal

/-!
# Arbitrary parameters and disconnected endpoints of the finite diagonal
-/

open CategoryTheory SimplicialCategory MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.FinitePathDiagonalTests

open InfinityCosmos HomotopyTwoCategory Quasicategories ContractibleLegPaths
open AdjunctionTriangles UnitChoices FiniteStage

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]
  (s : (eligibleUnitRepresentatives f g : SSet) ⟶ UnitChoices.obj f g)
  (hs : s ≫ UnitChoices.unit f g = 𝟙 _)
  (x : (eligibleUnitRepresentatives f g : SSet) _⦋0⦌)
  (y : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌)

local notation "η" => edge f g (pt x)
local notation "ε" => counitEdge f g (pt y)
local notation "t" => s ≫ toCounit f g
local notation "z" => NatTrans.app (t) _ x
local notation "W" => cylinderMappingFiber z y
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "S" => spaceOverTriangles f g η ε
local notation "P" => projection f g η ε
local notation "p" => (P ≫ fst L R)
local notation "q" => (P ≫ snd L R)

include hs in
theorem families :
    ∃ (j : L ⟶ S) (l : L ⟶ W) (r : R ⟶ W),
      HasSimplicialHomotopyInverse j ∧ HasSimplicialHomotopyInverse (l ⊗ₘ r) ∧
      ∀ {T : SSet.{v}} (b : T ⟶ L),
        b ≫ j ≫ p = b ∧ b ≫ j ≫ P ≫ (l ⊗ₘ r) = lift (b ≫ l) (b ≫ l) := by
  obtain ⟨j, l, r, a, e, _, _, h, _, d⟩ := selected_diagonal f g s hs x y
  refine ⟨j, l, r, e, h, ?_⟩
  intro T b
  rw [a, d, ← Category.assoc, CartesianMonoidalCategory.comp_lift, Category.comp_id]
  exact ⟨rfl, rfl⟩

include hs in
theorem disconnected (h : π₀.mk z ≠ π₀.mk y) :
    ¬ SSet.Nonempty L ∧ ¬ SSet.Nonempty R ∧ ¬ SSet.Nonempty S := by
  obtain ⟨_, l, r, _⟩ := selected_diagonal f g s hs x y
  have hw : ¬ SSet.Nonempty W := fun ⟨w⟩ ↦
    h (π₀.sound (cylinderMappingFiberVertexEquiv _ _ w))
  exact ⟨fun a ↦ hw (nonempty_of_hom l), fun b ↦ hw (nonempty_of_hom r),
    fun c ↦ hw (nonempty_of_hom (p ≫ l))⟩

theorem relative {A B : SSet.{v}} (i : A ⟶ B) [Mono i]
    (k : A ⟶ S) (b : B ⟶ L) (h : k ≫ p = i ≫ b) :
    ∃ j : B ⟶ S, i ≫ j = k ∧ j ≫ p = b ∧ i ≫ j ≫ q = k ≫ q := by
  have := (eligible_projections f g x y).1 i (monomorphisms.infer_property i)
  have c : CommSq k i p b := ⟨h⟩
  exact ⟨c.lift, c.fac_left, c.fac_right, by rw [← Category.assoc, c.fac_left]⟩

end

end LeanFormalizations.FinitePathDiagonalTests
