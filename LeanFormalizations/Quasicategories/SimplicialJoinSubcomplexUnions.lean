module

public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Nonempty unions of subcomplexes in joins

Joining an inclusion of a nonempty union of subcomplexes with a fixed
simplicial set gives the union of the images of the joined inclusions.
The nonempty condition allows the empty segment of a cut to use the
singleton augmentation at any member of the family.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem terminalAugmentation_iSup_range_iff {Y : SSet.{u}} {ι : Type*} [Nonempty ι]
    (A : ι → Y.Subcomplex) (K : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.obj Y).obj K) :
    z ∈ Set.range ((terminalAugmentation.map (⨆ i, A i).ι).app K) ↔
      ∃ i, z ∈ Set.range ((terminalAugmentation.map (A i).ι).app K) := by
  rcases K with ⟨K⟩
  cases K with
  | star =>
    constructor
    · intro _
      obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨i, PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
    · intro _
      exact ⟨PUnit.unit, @Subsingleton.elim PUnit inferInstance _ _⟩
  | of K =>
    let z' : Y.obj (op K) := z
    change z' ∈ (SSet.Subcomplex.range (⨆ i, A i).ι).obj (op K) ↔
      ∃ i, z' ∈ (SSet.Subcomplex.range (A i).ι).obj (op K)
    simp only [Subfunctor.range_ι, Subfunctor.iSup_obj, Set.mem_iUnion]

/-- With a fixed left factor, the range of the joined union is the union of
the joined ranges, for any nonempty family of subcomplexes. -/
theorem simplicialJoin_range_iSup_right (X : SSet.{u}) {Y : SSet.{u}} {ι : Type*}
    [Nonempty ι] (A : ι → Y.Subcomplex) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ (⨆ i, A i).ι)) =
      ⨆ i, SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ (A i).ι)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
    simplicialJoin_map_mem_range_iff, terminalAugmentation_iSup_range_iff]
  constructor
  · rintro ⟨h, i, hi⟩
    exact ⟨i, h, hi⟩
  · rintro ⟨i, h, hi⟩
    exact ⟨h, i, hi⟩

/-- With a fixed right factor, the range of the joined union is the union of
the joined ranges, for any nonempty family of subcomplexes. -/
theorem simplicialJoin_range_iSup_left {X : SSet.{u}} (Y : SSet.{u}) {ι : Type*}
    [Nonempty ι] (A : ι → X.Subcomplex) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map ((⨆ i, A i).ι ×ₘ 𝟙 Y)) =
      ⨆ i, SSet.Subcomplex.range (simplicialJoinBifunctor.map ((A i).ι ×ₘ 𝟙 Y)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.range_obj,
    simplicialJoin_map_mem_range_iff, terminalAugmentation_iSup_range_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, h⟩

private def adjacentFaces : Bool → (Δ[2] : SSet.{u}).Subcomplex
  | false => SSet.stdSimplex.face {0, 1}
  | true => SSet.stdSimplex.face {1, 2}

-- The fixed left point belongs to every joined range and therefore to their union.
example :
    let z := (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[2]).app (op ⦋0⦌)
      (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
    z ∈ (SSet.Subcomplex.range
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (⨆ i, adjacentFaces i).ι))).obj (op ⦋0⦌) := by
  dsimp only
  rw [simplicialJoin_range_iSup_right]
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨false, (simplicialJoinInl (Δ[0] : SSet.{u}) (adjacentFaces false : SSet.{u})).app
    (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌)), ?_⟩
  have h := simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (adjacentFaces false).ι
  rw [Category.id_comp] at h
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (NatTrans.congr_app h (op ⦋0⦌)) _

end LeanFormalizations.Quasicategories
