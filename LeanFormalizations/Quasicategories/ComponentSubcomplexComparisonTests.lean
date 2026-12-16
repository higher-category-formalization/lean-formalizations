module

import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Select one of two parallel arrow classes

Insert the nerve of the walking parallel pair into its coherent cylinder.
The distinction between the two classes follows `FiberedArrowRepresentativesTests`.
The coherent interval argument follows `CylinderMappingFiberEquivalenceTests`.

Mathlib APIs under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Walking parallel pair][parallel] by Kim Morrison and Markus Himmel (copyright 2018 Kim Morrison).
* [Edge classes][classes] by Mario Carneiro, Emily Riehl and Joël Riou
  (copyright 2024 Mario Carneiro and Emily Riehl).
* [Walking isomorphism][iso] by Johns Hopkins Category Theory Seminar and Arnoud
  van der Leer (copyright 2026 Johns Hopkins Category Theory Seminar).
* [Nerve edges][nerve] by Joël Riou (copyright 2022), [nerve quasicategories][qc]
  by Johan Commelin, Emily Riehl and Nick Ward (copyright 2024 Nick Ward).
* [Simplicial homotopies][homotopy] by Joël Riou (copyright 2026).
* [Inner fibrations][inner] by Jack McKoen (copyright 2026).

[homotopy]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Homotopy.lean#L46-L66
[inner]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/InnerFibration.lean#L59-L100
[iso]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L134-L165
[nerve]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L226
[qc]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L27-L34
[parallel]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Equalizers.lean#L59-L126
[classes]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L278-L291
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace LeanFormalizations.ComponentSubcomplexComparisonTests

open Quasicategories

noncomputable section

private abbrev A := nerve WalkingParallelPair
private abbrev B := A ⊗ coherentIso.{0}
private abbrev i : A ⟶ B := lift (𝟙 A) (SSet.const coherentIso.x₀)

private abbrev x : A _⦋0⦌ := nerveEquiv.symm WalkingParallelPair.zero
private abbrev y : A _⦋0⦌ := nerveEquiv.symm WalkingParallelPair.one

private abbrev l : A.Edge x y := nerve.edgeMk WalkingParallelPairHom.left
private abbrev r : A.Edge x y := nerve.edgeMk WalkingParallelPairHom.right

private theorem left_ne_right : homMk l ≠ homMk r := by
  intro h
  have t : homMk l ≫ homMk (nerve.edgeMk (𝟙 WalkingParallelPair.one)) = homMk r := by
    simp [HomotopyCategory.homMk_id, h]
  have u := (nerve.nonempty_compStruct_iff WalkingParallelPairHom.left
    (𝟙 WalkingParallelPair.one) WalkingParallelPairHom.right).mp
    (ArrowHomotopyComparison.compStruct_of_homMk_comp_eq t)
  rw [Category.comp_id] at u
  cases u

local instance : B.Quasicategory := by
  let : InnerFibration (fst A coherentIso.{0}) :=
    ⟨fun _ _ a ha ↦ coherentIso.rlp_cylinder_fst A a (innerHornInclusions_le_monomorphisms _ ha)⟩
  exact quasicategory_of_innerFibration (fst A coherentIso.{0})

private theorem equiv_i : categoricalEquivalences i :=
  coherentIso.categoricalEquivalence_cylinder_endpoint A coherentIso.x₀

/-- The other endpoint of the coherent interval is absent from the image. -/
theorem notIso : ¬ IsIso i := by
  intro h
  have he : Function.Surjective (i.app (Opposite.op ⦋0⦌)) :=
    (epi_iff_surjective _).mp inferInstance
  obtain ⟨z, hz⟩ := he (x, coherentIso.x₁)
  exact Bool.false_ne_true (congrArg (fun v : B _⦋0⦌ ↦ WalkingIso.equivBool (v.2.obj 0)) hz)

private abbrev P (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : Prop := f = homMk l

private abbrev Q (g : HomotopyCategory.mk (i.app _ x) ⟶ HomotopyCategory.mk (i.app _ y)) :
    Prop := g = (mapHomotopyCategory i).map (homMk l)

private theorem selectsLeft (f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    P f ↔ Q ((mapHomotopyCategory i).map f) := by
  let := isEquivalence_hoFunctor_map_of_categoricalEquivalences equiv_i
  exact ⟨congrArg (mapHomotopyCategory i).map, fun h ↦ (mapHomotopyCategory i).map_injective h⟩

private abbrev selected := cylinderMappingFiberComponentSubcomplex x y P

private abbrev v (a : A.Edge x y) := (cylinderMappingFiberVertexEquiv x y).symm a

/-- The left edge is selected and the right edge is excluded. -/
theorem properSelection :
    v l ∈ selected.obj (Opposite.op ⦋0⦌) ∧ v r ∉ selected.obj (Opposite.op ⦋0⦌) := by
  simp only [selected, cylinderMappingFiberComponentSubcomplex, mem_componentSubcomplex_obj_zero,
    cylinderMappingFiberComponentsEquiv_mk, v, Equiv.apply_symm_apply, P]
  exact ⟨trivial, Ne.symm left_ne_right⟩

private theorem sameComponent {X Y : SSet.{0}} {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    (z : X _⦋0⦌) : π₀.mk (f.app _ z) = π₀.mk (g.app _ z) := by
  have hz : π₀.mk ((ι₀ (X := X)).app _ z) = π₀.mk ((ι₁ (X := X)).app _ z) := by
    refine π₀.sound (Edge.mk ((Edge.id z).edge, stdSimplex.edge 1 0 1 (by decide)) ?_ ?_)
    · exact Prod.ext (Edge.id z).src_eq (stdSimplex.obj₀Equiv.injective rfl)
    · exact Prod.ext (Edge.id z).tgt_eq (stdSimplex.obj₀Equiv.injective rfl)
  have ht : π₀.mk (((ι₀ (X := X)) ≫ H.h).app _ z) =
      π₀.mk (((ι₁ (X := X)) ≫ H.h).app _ z) := congrArg (mapπ₀ H.h) hz
  simpa only [H.h₀, H.h₁] using ht

private abbrev F := cylinderMappingFiber x y
private abbrev allArrows : F.Subcomplex := componentSubcomplex (fun _ ↦ True)

/-- Even with both spaces inhabited, just preserving the selection is insufficient. -/
private theorem missingRight (k : (selected : SSet) ⟶ (allArrows : SSet))
    (h : k ≫ allArrows.ι = selected.ι) : ¬ HasSimplicialHomotopyInverse k := by
  rintro ⟨t, _, ⟨H⟩⟩
  let w : (allArrows : SSet) _⦋0⦌ :=
    ⟨v r, (mem_componentSubcomplex_obj_zero _ _).2 trivial⟩
  have he := congrArg (mapπ₀ allArrows.ι) (sameComponent H w)
  change π₀.mk ((k ≫ allArrows.ι).app _ (t.app _ w)) = π₀.mk (v r) at he
  rw [h] at he
  have hp := (mem_componentSubcomplex_obj_zero (fun c ↦ P (cylinderMappingFiberComponentsEquiv x y c))
    (selected.ι.app _ (t.app _ w))).1 (t.app _ w).property
  exact properSelection.2 ((mem_componentSubcomplex_obj_zero _ _).2 (he ▸ hp))

/-- Enlarging the selection in the codomain loses the right component of the inverse. -/
theorem preservationOnlyFails :
    ¬ HasSimplicialHomotopyInverse
      (componentSubcomplexMap (𝟙 F) (fun c ↦ P (cylinderMappingFiberComponentsEquiv x y c))
        (fun _ ↦ True) (fun _ _ ↦ trivial)) := by
  apply missingRight
  exact (componentSubcomplexMap_ι _ _ _ _).trans (Category.comp_id _)

/-- The two image representatives remain separated by the target predicate. -/
theorem imageSelection :
    let c := cylinderMappingFiberComponentSubcomplex (i.app _ x) (i.app _ y) Q
    let u := cylinderMappingFiberMap i x y
    u.app _ (v l) ∈ c.obj (Opposite.op ⦋0⦌) ∧ u.app _ (v r) ∉ c.obj (Opposite.op ⦋0⦌) := by
  simp only [cylinderMappingFiberComponentSubcomplex, mem_componentSubcomplex_obj_zero,
    ← mapπ₀_mk, cylinderMappingFiberComponentsEquiv_naturality, ← selectsLeft,
    cylinderMappingFiberComponentsEquiv_mk, v, Equiv.apply_symm_apply, P]
  exact ⟨trivial, Ne.symm left_ne_right⟩

/-- A genuine categorical equivalence compares the two proper selections. -/
theorem selectedComparison :
    HasSimplicialHomotopyInverse
      (cylinderMappingFiberComponentSubcomplexMap i x y P Q (fun f ↦ (selectsLeft f).1)) :=
  hasSimplicialHomotopyInverse_cylinderMappingFiberComponentSubcomplexMap i x y P Q
    equiv_i selectsLeft

/-- The left edge is read back after actual postcomposition. -/
theorem imageLeft :
    let k := cylinderMappingFiberComponentSubcomplexMap i x y P Q (fun f ↦ (selectsLeft f).1)
    let w := (⟨v l, properSelection.1⟩ : (selected : SSet) _⦋0⦌)
    cylinderMappingFiberVertexEquiv _ _ (k.app _ w).val = l.map i := by
  let w := (⟨v l, properSelection.1⟩ : (selected : SSet) _⦋0⦌)
  have e := ConcreteCategory.congr_hom (congr_app (cylinderMappingFiberComponentSubcomplexMap_ι
    i x y P Q (fun f ↦ (selectsLeft f).1)) (Opposite.op ⦋0⦌)) w
  refine (congrArg (cylinderMappingFiberVertexEquiv _ _) e).trans ?_
  change cylinderMappingFiberVertexEquiv _ _ ((cylinderMappingFiberMap i x y).app _ (v l)) = _
  rw [cylinderMappingFiberVertexEquiv_naturality, v, Equiv.apply_symm_apply]

/-- Both selections can be empty even though both ambient spaces have vertices. -/
theorem emptySelection :
    IsEmpty ((cylinderMappingFiberComponentSubcomplex x y (fun _ ↦ False) : SSet) _⦋0⦌) ∧
    IsEmpty ((cylinderMappingFiberComponentSubcomplex (i.app _ x) (i.app _ y)
      (fun _ ↦ False) : SSet) _⦋0⦌) ∧
    HasSimplicialHomotopyInverse
      (cylinderMappingFiberComponentSubcomplexMap i x y (fun _ ↦ False) (fun _ ↦ False)
        (fun _ h ↦ h)) := by
  refine ⟨⟨fun w ↦ ?_⟩, ⟨fun w ↦ ?_⟩, hasSimplicialHomotopyInverse_cylinderMappingFiberComponentSubcomplexMap
    i x y _ _ equiv_i (fun _ ↦ Iff.rfl)⟩
  all_goals exact (mem_componentSubcomplex_obj_zero (fun _ ↦ False) w.val).1 w.property

end

end LeanFormalizations.ComponentSubcomplexComparisonTests
