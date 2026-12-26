module

import LeanFormalizations.InfinityCosmos.SelectedCounitPaths
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Test the two comparison maps on families and both possible triangle
choices at the walking arrow. The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.SelectedCounitPathsTests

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
theorem families :
    ∃ (l : L ⟶ D) (r : R ⟶ D), HasSimplicialHomotopyInverse (l ⊗ₘ r) ∧
        ∀ {T : SSet.{v}} (a : T ⟶ L) (b : T ⟶ R),
          lift a b ≫ (l ⊗ₘ r) = lift (a ≫ l) (b ≫ r) := by
  obtain ⟨l, r, _, _, h⟩ := selected_paths f g s hs x y
  refine ⟨l, r, h, ?_⟩
  intro T a b
  apply CartesianMonoidalCategory.hom_ext <;> simp

include hs in
theorem atSelection :
    Nonempty (leftSpace f g η e _⦋0⦌) ∧ Nonempty (rightSpace f g η e _⦋0⦌) ∧
      ∃ l : leftSpace f g η e ⟶ cylinderMappingFiber z z, HasSimplicialHomotopyInverse l := by
  obtain ⟨β, α⟩ := selected_fillers f g s hs x
  obtain ⟨l, _, h, _⟩ := selected_paths f g s hs x z
  exact ⟨⟨leftVertexEquiv f g η e β⟩, ⟨rightVertexEquiv f g η e α⟩, l, h⟩

end

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (a : (eligibleUnitRepresentatives i i : SSet) ⟶
          (eligibleCounitRepresentatives i i : SSet))
      (x : (eligibleUnitRepresentatives i i : SSet) _⦋0⦌),
      HasSimplicialHomotopyInverse a ∧
      ∃ l : rightSpace i i (edge i i (pt x)) (counitEdge i i (pt (a.app _ x))) ⟶
          cylinderMappingFiber (a.app _ x) (a.app _ x), HasSimplicialHomotopyInverse l := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨d, hu, _⟩ := (exists_adjunction_iff i i _ _).mpr ⟨β, α⟩
  let x : (eligibleUnitRepresentatives i i : SSet) _⦋0⦌ :=
    ⟨_, (mem_eligibleUnitRepresentatives_iff i i _).mpr ⟨d, hu⟩⟩
  obtain ⟨a, h, k⟩ := exists_path_equivalence i i
  obtain ⟨_, r, _, j, _⟩ := k x (a.app _ x)
  exact ⟨a, x, h, r, j⟩

end

end LeanFormalizations.SelectedCounitPathsTests
