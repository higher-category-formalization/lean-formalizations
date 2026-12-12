module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Single-edge representatives of homotopy-category arrows

In a quasicategory every composite of edges is represented by a single
edge with the original endpoints. This is the representation used in
Riehl–Verity, *Elements of ∞-Category Theory*, Lemmas 1.4.3(i) and 3.1.5.

The proof factors the induction from `HomotopyTwoCategory.exists_edge`.
It uses Mathlib's
[`HomotopyCat.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L569-L604)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro
and Emily Riehl) and the
[inner horn filler](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncatedQuasicategory.lean#L27-L49)
by Joël Riou (copyright (c) 2026 Joël Riou). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory SSet

universe u

namespace LeanFormalizations.Quasicategories

/-- An arrow of the homotopy category of a quasicategory has a representative
between exactly the vertices of its source and target. -/
theorem exists_edge_of_homotopyCategory_hom {X : SSet.{u}} [X.Quasicategory]
    {x y : X.HomotopyCategory} (a : x ⟶ y) :
    ∃ e : X.Edge (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y),
      HomotopyCategory.homMk e = a := by
  induction a using HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | comp a b ha hb =>
    obtain ⟨e, rfl⟩ := ha
    obtain ⟨d, rfl⟩ := hb
    obtain ⟨⟨k, hk⟩⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated d.toTruncated
    exact ⟨Edge.ofTruncated k, (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofTruncated hk)).symm⟩

end LeanFormalizations.Quasicategories
