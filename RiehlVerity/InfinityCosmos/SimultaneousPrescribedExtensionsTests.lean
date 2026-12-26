module

import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Simultaneous edge and triangle extensions

Vary a triangle over the whole core of triangle diagrams. Use its first face
and the triangle itself to prescribe boundaries in two different dimensions.
The two chosen fillers form a section over this one parameter. We check the
action of the comparison on this section as well as its homotopy inverse on
total spaces. With no cells, projection to the parameter is an isomorphism.

Mathlib APIs used under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Products][products] by Kim Morrison and Bhavik Mehta, copyright (c) 2018 Kim Morrison.
* [Pullback lifts][pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
  Andrew Yang, Emily Riehl and Calle Sönne, copyright (c) 2018 Kim Morrison.
* [Pullbacks of isomorphisms][iso] by Andrew Yang, copyright (c) 2018 Kim Morrison.
* [Simplex boundaries][boundary] by Johan Commelin, Kim Morrison and Adam Topaz,
  copyright (c) 2021 Kim Morrison.
* [Faces][face] by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou,
  copyright (c) 2021 Kim Morrison.

[products]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L166-L199
[pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L161-L181
[iso]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Iso.lean#L64-L70
[boundary]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L38-L44
[face]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L327-L341
-/

open CategoryTheory Limits SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.SimultaneousPrescribedExtensionsTests

open Quasicategories

noncomputable section

private def dim : Bool → ℕ
  | false => 1
  | true => 2

private abbrev inclusion (j : Bool) : (∂Δ[dim j] : SSet.{0}) ⟶ Δ[dim j] :=
  (boundary (dim j)).ι

private def face : ∀ j : Bool, (Δ[dim j] : SSet.{0}) ⟶ Δ[2]
  | false => stdSimplex.δ 0
  | true => 𝟙 _

private abbrev param (Q : SSet.{0}) := extensionCore (Δ[2] : SSet.{0}) Q

private abbrev diagrams (Q : SSet.{0}) (j : Bool) : param Q ⟶ extensionCore Δ[dim j] Q :=
  extensionCoreRestriction (face j) Q

private abbrev prescription (Q : SSet.{0}) (j : Bool) :
    param Q ⟶ extensionCore ∂Δ[dim j] Q :=
  diagrams Q j ≫ extensionCoreRestriction (inclusion j) Q

variable {Q R : SSet.{0}} (m : Q ⟶ R)

private theorem compatible (j : Bool) :
    prescription Q j ≫ extensionCorePostcomp ∂Δ[dim j] m =
      extensionCorePostcomp Δ[2] m ≫ prescription R j := by
  unfold prescription diagrams
  rw [Category.assoc, extensionCoreRestriction_naturality, ← Category.assoc,
    extensionCoreRestriction_naturality, Category.assoc]

private abbrev restrictBoth (Q : SSet.{0}) :=
  Limits.Pi.map (fun j => extensionCoreRestriction (inclusion j) Q)

/-- The two given diagrams provide simultaneous fillers over the same parameter. -/
private def chosen (Q : SSet.{0}) :
    param Q ⟶ pullback (restrictBoth Q) (Limits.Pi.lift (prescription Q)) :=
  pullback.lift (Limits.Pi.lift (diagrams Q)) (𝟙 _) (by
    apply Limits.Pi.hom_ext
    intro j
    simp [restrictBoth, prescription])

theorem chosen_snd (Q : SSet.{0}) :
    chosen Q ≫ pullback.snd _ _ = 𝟙 (param Q) :=
  pullback.lift_snd _ _ _

@[reassoc]
private theorem chosen_fst (Q : SSet.{0}) (j : Bool) :
    chosen Q ≫ pullback.fst _ _ ≫ Limits.Pi.π _ j = diagrams Q j := by
  simp [chosen]

private abbrev compareBoth :=
  simultaneousPrescribedExtensionMap
    (Q := fun _ => Q) (Q' := fun _ => R) inclusion (fun _ => m)
    (extensionCorePostcomp Δ[2] m) (prescription Q) (prescription R) (compatible m)

/-- Postcomposing the two chosen fillers agrees with first postcomposing the
common triangle and then taking its face and the triangle itself. -/
theorem compareChosen :
    chosen Q ≫ compareBoth m = extensionCorePostcomp Δ[2] m ≫ chosen R := by
  apply pullback.hom_ext
  · apply Limits.Pi.hom_ext
    intro j
    unfold compareBoth
    simp only [Category.assoc, simultaneousPrescribedExtensionMap_fst_π, chosen_fst,
      chosen_fst_assoc]
    exact extensionCoreRestriction_naturality (face j) m
  · unfold compareBoth
    rw [Category.assoc, simultaneousPrescribedExtensionMap_snd, ← Category.assoc,
      chosen_snd, Category.id_comp, Category.assoc, chosen_snd, Category.comp_id]

/-- The comparison on all compatible pairs of fillers has a homotopy inverse. -/
theorem compareEdgeAndTriangle [Q.Quasicategory] [R.Quasicategory]
    (hm : categoricalEquivalences m) : HasSimplicialHomotopyInverse (compareBoth m) := by
  let : (param Q).KanComplex := kanComplex_equivalenceCore _
  let : (param R).KanComplex := kanComplex_equivalenceCore _
  exact hasSimplicialHomotopyInverse_simultaneousPrescribedExtensionMap
    (Q := fun _ => Q) (Q' := fun _ => R) inclusion (fun _ => m)
    (extensionCorePostcomp Δ[2] m) (prescription Q) (prescription R) (compatible m)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => hm)
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
      (hm.ihom_map Δ[2]))

/-- With no new cells the unique projection to the original parameter is an isomorphism. -/
theorem emptyProjection {T : SSet.{0}} {A B Q : Empty → SSet.{0}}
    (i : ∀ j, A j ⟶ B j) (b : ∀ j, T ⟶ extensionCore (A j) (Q j)) :
    IsIso (pullback.snd (simultaneousExtensionCoreRestriction i Q)
      (Limits.Pi.lift b)) := by
  let p := simultaneousExtensionCoreRestriction i Q
  let : IsIso p := by
    refine ⟨Limits.Pi.map (fun j => Empty.elim j), ?_, ?_⟩ <;>
      apply Limits.Pi.hom_ext <;> intro j <;> exact Empty.elim j
  change IsIso (pullback.snd p _)
  infer_instance

/-- The empty comparison still changes the parameter by the specified map. -/
theorem compareEmpty {T T' : SSet.{0}} [T.KanComplex] [T'.KanComplex]
    (r : T ⟶ T') (hr : HasSimplicialHomotopyInverse r)
    {A B Q Q' : Empty → SSet.{0}} (i : ∀ j, A j ⟶ B j) (m : ∀ j, Q j ⟶ Q' j)
    (b : ∀ j, T ⟶ extensionCore (A j) (Q j)) (b' : ∀ j, T' ⟶ extensionCore (A j) (Q' j)) :
    let c := simultaneousPrescribedExtensionMap i m r b b' (fun j => Empty.elim j)
    HasSimplicialHomotopyInverse c ∧
      c ≫ pullback.snd _ _ =
        pullback.snd (simultaneousExtensionCoreRestriction i Q) (Limits.Pi.lift b) ≫ r := by
  exact ⟨hasSimplicialHomotopyInverse_simultaneousPrescribedExtensionMap i m r b b'
    (fun j => Empty.elim j) (fun j => Empty.elim j) (fun j => Empty.elim j)
    (fun j => Empty.elim j) (fun j => Empty.elim j) hr,
    simultaneousPrescribedExtensionMap_snd i m r b b' (fun j => Empty.elim j)⟩

end

end LeanFormalizations.SimultaneousPrescribedExtensionsTests
