module

public import LeanFormalizations.InfinityCosmos.VaryingCounitProjection
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The graph on eligible representatives

In adjunction-lifts §2, restrict to the triples with the right triangle
of *Elements* Definition 2.1.1. Choose the two sections independently.
The resulting maps between the unit and counit spaces are explicit
homotopy inverses. The section over units compares the graph strictly
over the product. Its deformation back to all triples fixes the unit.
-/

public section

open CategoryTheory SimplicialCategory MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (lift fst)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

open HomotopyTwoCategory Quasicategories

noncomputable section

private theorem round_trip {A B P : SSet.{v}} (p : P ⟶ A) (q : P ⟶ B)
    (s : A ⟶ P) (t : B ⟶ P) (hs : s ≫ p = 𝟙 _) (ht : t ≫ q = 𝟙 _)
    (hq : (monomorphisms SSet).rlp q) :
    Nonempty (SSet.Homotopy ((s ≫ q) ≫ t ≫ p) (𝟙 A)) := by
  have h : ((s ≫ q) ≫ t) ≫ q = s ≫ q := by rw [Category.assoc, ht, Category.comp_id]
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hq h rfl
  exact ⟨homotopyOfCoherentCylinder (H ≫ p)
    (by rw [← Category.assoc, h₀, Category.assoc]) (by rw [← Category.assoc, h₁, hs])⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "W" => (eligibleCounitRepresentatives f g : SSet)
local notation "P" => obj f g
local notation "p" => unit f g
local notation "q" => toCounit f g

/-- The inverse is obtained from any section in the other direction. -/
theorem section_round_trips (s : U ⟶ P) (t : W ⟶ P)
    (hs : s ≫ p = 𝟙 _) (ht : t ≫ q = 𝟙 _) :
    Nonempty (SSet.Homotopy ((s ≫ q) ≫ t ≫ p) (𝟙 U)) ∧
    Nonempty (SSet.Homotopy ((t ≫ p) ≫ s ≫ q) (𝟙 W)) :=
  ⟨round_trip p q s t hs ht (trivial_toCounit f g),
   round_trip q p t s ht hs (trivial_unit f g)⟩

/-- The chosen graph maps to the triples over the product. Its homotopy
inverse is projection to units, with the deformation over units. -/
theorem graph_section (s : U ⟶ P) (hs : s ≫ p = 𝟙 _) :
    s ≫ lift p q = lift (𝟙 _) (s ≫ q) ∧ HasSimplicialHomotopyInverse s ∧
    ∃ H : P ⊗ coherentIso ⟶ P,
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = p ≫ s ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = 𝟙 _ ∧
      H ≫ p = fst _ _ ≫ p := by
  obtain ⟨H, a, b, c⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (trivial_unit f g) (show (p ≫ s) ≫ p = p by rw [Category.assoc, hs, Category.comp_id])
    (Category.id_comp _)
  refine ⟨by rw [CartesianMonoidalCategory.comp_lift, hs], ?_, H, a, b, c⟩
  exact ⟨p, ⟨simplicialHomotopyOfCylinder (fst U Δ[1]) (by simp [hs]) (by simp)⟩,
    ⟨homotopyOfCoherentCylinder H a b⟩⟩

/-- Any selected counit map is a simplicial homotopy equivalence. -/
theorem section_equivalence (s : U ⟶ P) (hs : s ≫ p = 𝟙 _) :
    HasSimplicialHomotopyInverse (s ≫ q) := by
  obtain ⟨t, _, ht, _⟩ := exists_coherentSection_of_rlp_monomorphisms (trivial_toCounit f g)
  exact ⟨t ≫ p, section_round_trips f g s t hs ht⟩

/-- The graph description, including an empty base and no chosen data. -/
theorem exists_graph_equivalence :
    ∃ (a : U ⟶ W) (s : U ⟶ P),
      s ≫ lift p q = lift (𝟙 _) a ∧ HasSimplicialHomotopyInverse s ∧
      HasSimplicialHomotopyInverse a ∧
      ∀ x y, mapπ₀ a x = y ↔ ∃ adj : Bicategory.Adjunction f g,
        adj.unit = (eligibleUnitComponentsEquiv f g x).val ∧
        adj.counit = (eligibleCounitComponentsEquiv f g y).val := by
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms (trivial_unit f g)
  obtain ⟨h, i, _⟩ := graph_section f g s hs
  exact ⟨_, s, h, i, section_equivalence f g s hs, section_graph_iff f g s hs⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices
