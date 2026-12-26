module

public import LeanFormalizations.InfinityCosmos.UnitCounitGraph
public import LeanFormalizations.InfinityCosmos.CommonCounitPaths

/-!
# The path space at the selected counit

For adjunction-lifts §2, fix a section over eligible units. In both
triangle comparisons of *Elements* Definition 2.1.1 use the actual
counit selected by the section as the starting point. The target is
any eligible counit, even when incompatible with the given unit.
-/

public section

open CategoryTheory SimplicialCategory MonoidalCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

open HomotopyTwoCategory Quasicategories ContractibleLegPaths

noncomputable section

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

include hs in
/-- The selected edge itself admits both triangles with the given unit. -/
theorem selected_fillers :
    Nonempty (LeftFiller f g η e × RightFiller f g η e) := by
  apply (exists_adjunction_iff f g η e).mp
  obtain ⟨a, hu, hc⟩ := section_components f g s hs (π₀.mk x)
  refine ⟨a, hu.trans ?_, hc.trans ?_⟩
  · rw [eligibleUnitComponentsEquiv_val, mapπ₀_mk, edge, SSet.yonedaEquiv_comp, pt,
      SSet.yonedaEquiv_const]
    exact cylinderMappingFiberTwoCellEquiv_mk _
  · rw [mapπ₀_mk, eligibleCounitComponentsEquiv_val, mapπ₀_mk, counitEdge,
      SSet.yonedaEquiv_comp, pt, SSet.yonedaEquiv_const]
    exact cylinderMappingFiberTwoCellEquiv_mk _

omit [Quasicategory (sHom X X)] [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)] in
private theorem exact_endpoint
    {w : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌}
    (h : pt w.val = Transpose.vertex ε) : w = y := by
  have a := Varying.vertex_edge (pt y ≫ (eligibleCounitRepresentatives f g).ι)
  have b : pt w.val = pt y ≫ (eligibleCounitRepresentatives f g).ι := h.trans a.symm
  apply Subtype.ext
  have d := congrArg SSet.yonedaEquiv b
  simp only [pt, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at d
  exact d

local notation "D" => cylinderMappingFiber z y
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε

include hs in
/-- Both triangle spaces use the very same path space inside the eligible
counits. Taking the independent product gives its square. -/
theorem selected_paths :
    ∃ (l : L ⟶ D) (r : R ⟶ D), HasSimplicialHomotopyInverse l ∧
      HasSimplicialHomotopyInverse r ∧ HasSimplicialHomotopyInverse (l ⊗ₘ r) := by
  obtain ⟨β, α⟩ := selected_fillers f g s hs x
  obtain ⟨a, b, ha, hb, h⟩ := CommonCounit.product f g η e ε α β
    (counitEdge_eligible f g (pt y))
  rw [exact_endpoint f g z ha, exact_endpoint f g y hb] at h
  exact h

/-- Choose a single equivalence once. The path formula at every pair uses
its value, with no additional reference data supplied by the caller. -/
theorem exists_path_equivalence :
    ∃ a : (eligibleUnitRepresentatives f g : SSet) ⟶
        (eligibleCounitRepresentatives f g : SSet),
      HasSimplicialHomotopyInverse a ∧
      ∀ x y,
      ∃ (l : leftSpace f g (edge f g (pt x)) (counitEdge f g (pt y)) ⟶
          cylinderMappingFiber (a.app _ x) y)
        (r : rightSpace f g (edge f g (pt x)) (counitEdge f g (pt y)) ⟶
          cylinderMappingFiber (a.app _ x) y),
        HasSimplicialHomotopyInverse l ∧ HasSimplicialHomotopyInverse r ∧
        HasSimplicialHomotopyInverse (l ⊗ₘ r) := by
  obtain ⟨u, _, hu, _⟩ := exists_coherentSection_of_rlp_monomorphisms (trivial_unit f g)
  exact ⟨_, section_equivalence f g u hu, selected_paths f g u hu⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices
