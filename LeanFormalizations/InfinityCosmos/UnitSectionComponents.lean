module

public import LeanFormalizations.InfinityCosmos.VaryingUnitChoices
import all LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import LeanFormalizations.InfinityCosmos.SmotheringAdjunctions
import LeanFormalizations.InfinityCosmos.SmotheringEquivalences
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# The component graph of the counit chosen over an eligible unit

For the graph calculation in [Adjunction lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md),
restrict any section to the actual counit. Its component is determined
by the adjunction in the homotopy 2-category (*Elements* Definition 2.1.1).
No point of the space of eligible units is required.
-/

public section

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

open HomotopyTwoCategory Quasicategories Transpose

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "W" => (eligibleCounitRepresentatives f g : SSet)
local notation "P" => obj f g

/-- The eligible counit of a varying triple. -/
def toCounit : P ⟶ W := (eligible_counit f g).choose

theorem toCounit_ι :
    toCounit f g ≫ (eligibleCounitRepresentatives f g).ι = counit f g :=
  (eligible_counit f g).choose_spec

private theorem witness (z : Δ[0] ⟶ U) :
    ∃ (w : Δ[0] ⟶ P) (a : Bicategory.Adjunction f g),
      w ≫ unit f g = z ∧ a.unit = edgeTwoCell (edge f g z) ∧
      a.counit = (eligibleCounitComponentsEquiv f g
        (mapπ₀ (toCounit f g) (π₀.mk (SSet.yonedaEquiv w)))).val := by
  let η := edge f g z
  obtain ⟨e, ⟨β, α⟩⟩ := CounitChoices.witnesses f g η (eligible_unit f g z)
  obtain ⟨a, hu, hc⟩ := (exists_adjunction_iff f g η e).mpr ⟨β, α⟩
  obtain ⟨j, _, r⟩ := CounitChoices.fiber f g η e
  obtain ⟨i, p, k, _⟩ := fiber f g z
  let d := SSet.yonedaEquiv.symm (rightVertexEquiv f g η e α)
  let w := d ≫ j ≫ i
  have hw : w ≫ counit f g = vertex e := by
    rw [show w = d ≫ j ≫ i from rfl, Category.assoc, Category.assoc, k, r.w,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  refine ⟨w, a, ?_, hu, ?_⟩
  · rw [show w = d ≫ j ≫ i from rfl, Category.assoc, Category.assoc, p.w,
      ← Category.assoc j, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _),
      Category.id_comp]
  · rw [eligibleCounitComponentsEquiv_val, ← mapπ₀_comp_apply, toCounit_ι, mapπ₀_mk,
      ← SSet.yonedaEquiv_comp, hw, CounitChoices.edge_vertex]
    exact hc.trans (counitMappingComponentsEquiv_edgeComponent f g e).symm

variable (s : (eligibleUnitRepresentatives f g : SSet) ⟶ obj f g)
    (hs : s ≫ unit f g = 𝟙 _)

include hs in
/-- The counit of any section belongs to the adjunction specified by the unit class. -/
theorem section_components (x : π₀ U) :
    ∃ a : Bicategory.Adjunction f g,
      a.unit = (eligibleUnitComponentsEquiv f g x).val ∧
      a.counit = (eligibleCounitComponentsEquiv f g
        (mapπ₀ (s ≫ toCounit f g) x)).val := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  let z := SSet.yonedaEquiv.symm v
  obtain ⟨w, a, hw, hu, hc⟩ := witness f g z
  have hz : SSet.yonedaEquiv z = v := Equiv.apply_symm_apply _ _
  have t : mapπ₀ s (π₀.mk v) = π₀.mk (SSet.yonedaEquiv w) := by
    apply (SimplicialCategoryGenerators.bijective_mapπ₀
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_unit f g))).injective
    rw [← mapπ₀_comp_apply, hs, mapπ₀_id_apply, mapπ₀_mk, ← SSet.yonedaEquiv_comp, hw, hz]
  refine ⟨a, ?_, ?_⟩
  · rw [hu, edge, SSet.yonedaEquiv_comp, hz, eligibleUnitComponentsEquiv_val, mapπ₀_mk]
    exact (cylinderMappingFiberTwoCellEquiv_mk _).symm
  · rw [mapπ₀_comp_apply, t]
    exact hc

include hs in
theorem section_graph_iff (x : π₀ U) (y : π₀ W) :
    mapπ₀ (s ≫ toCounit f g) x = y ↔
      ∃ a : Bicategory.Adjunction f g,
        a.unit = (eligibleUnitComponentsEquiv f g x).val ∧
        a.counit = (eligibleCounitComponentsEquiv f g y).val := by
  obtain ⟨a, hu, hc⟩ := section_components f g s hs x
  constructor
  · rintro rfl
    exact ⟨a, hu, hc⟩
  · rintro ⟨b, bu, bc⟩
    apply (eligibleCounitComponentsEquiv f g).injective
    exact Subtype.ext (hc.symm.trans ((counit_eq_of_unit_eq a b (hu.trans bu.symm)).trans bc))

include hs in
theorem section_bijective : Function.Bijective (mapπ₀ (s ≫ toCounit f g)) := by
  constructor
  · intro x y h
    obtain ⟨a, hu, hc⟩ := section_components f g s hs x
    obtain ⟨b, bu, bc⟩ := section_components f g s hs y
    rw [h] at hc
    apply (eligibleUnitComponentsEquiv f g).injective
    exact Subtype.ext (hu.symm.trans ((unit_eq_of_counit_eq a b (hc.trans bc.symm)).trans bu))
  · intro y
    obtain ⟨a, hc⟩ := (eligibleCounitComponentsEquiv f g y).property
    obtain ⟨x, hx⟩ := (eligibleUnitComponentsEquiv f g).surjective ⟨a.unit, a, rfl⟩
    exact ⟨x, (section_graph_iff f g s hs x y).mpr ⟨a, (congrArg Subtype.val hx).symm, hc⟩⟩

include hs in
theorem section_independent (r : U ⟶ P) (hr : r ≫ unit f g = 𝟙 _) :
    mapπ₀ (s ≫ toCounit f g) = mapπ₀ (r ≫ toCounit f g) := by
  funext x
  exact (section_graph_iff f g s hs x _).mpr (section_components f g r hr x)

/-- An actual graph over U, including when U is empty. -/
theorem exists_section_graph :
    ∃ t : U ⟶ W, Function.Bijective (mapπ₀ t) ∧
      ∃ s : U ⟶ P, s ≫ unit f g = 𝟙 _ ∧ s ≫ toCounit f g = t := by
  obtain ⟨a, _, ha, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms (trivial_unit f g)
  exact ⟨_, section_bijective f g a ha, a, ha, rfl⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices
