module

public import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
public import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks

import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Joint detection of isomorphisms in simplicial pullbacks

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.1.5,
the conservativity assertion. Use the pullback square on equivalence
cores to recognize when a representative of an arbitrary arrow is
invertible. The proof of the edge criterion uses the same comparison
with the two-truncated homotopy category as `HomotopyGroupoidCriterion`.

The inverse triangles and homotopy-category calculations use Mathlib's
[`CompStruct`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L301-L349)
by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou),
[`HomotopyCat`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L392-L396)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario
Carneiro and Emily Riehl), and
[`TwoTruncated`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean#L190-L255)
by Julian Komaromy and Joël Riou (copyright (c) 2025 Julian Komaromy).
The pointwise argument uses
[`IsPullback.app`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L898-L905)
by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison)
and [pullbacks of types](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Types/Pullbacks.lean#L200-L214)
by Kim Morrison and Christian Merten (copyright (c) 2020 Kim Morrison).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions
are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- An edge lies in the equivalence core precisely when its ordinary
homotopy-category class is an isomorphism. -/
theorem edge_mem_equivalenceCore_iff_isIso_homMk {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) :
    e.edge ∈ (equivalenceCore X).obj (op ⦋1⦌) ↔ IsIso (HomotopyCategory.homMk e) := by
  rw [edge_mem_equivalenceCore_iff]
  constructor
  · rintro ⟨i⟩
    let j : e.InvStruct := i.ofEq rfl
    exact ⟨⟨HomotopyCategory.homMk j.inv,
      (HomotopyCategory.homMk_comp_homMk j.homInvId).trans (HomotopyCategory.homMk_id _),
      (HomotopyCategory.homMk_comp_homMk j.invHomId).trans (HomotopyCategory.homMk_id _)⟩⟩
  · intro h
    have he : (toEdgeHomotopyCategory X).map (HomotopyCategory.homMk e) =
        Truncated.HomotopyCategory₂.homMk e.toTruncated :=
      Truncated.HomotopyCategory.lift_map_homMk _ _
        (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x))
        (fun t ↦ t.homotopyCategory₂_fac) e.toTruncated
    have hi := (toEdgeHomotopyCategory X).map_isIso (HomotopyCategory.homMk e)
    rw [he] at hi
    obtain ⟨j⟩ := (edge_invStruct_iff_isIso₂ e).mpr hi
    exact ⟨j.ofEq rfl⟩

variable {P A E B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ E} {f : A ⟶ B} {p : E ⟶ B}
    (sq : IsPullback a b f p) (hp : quasicategoryIsofibrations p)

include sq hp in
/-- A simplex of a pullback along an isofibration belongs to its core
if both projections belong to their respective cores. -/
theorem mem_equivalenceCore_of_isPullback {n : SimplexCategoryᵒᵖ} (s : P.obj n)
    (ha : a.app n s ∈ (equivalenceCore A).obj n)
    (hb : b.app n s ∈ (equivalenceCore E).obj n) :
    s ∈ (equivalenceCore P).obj n := by
  have hw : f.app n (a.app n s) = p.app n (b.app n s) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w n) s
  have core := isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations sq hp
  obtain ⟨t, h₁, h₂⟩ := Types.exists_of_isPullback (core.app n)
    ⟨a.app n s, ha⟩ ⟨b.app n s, hb⟩
    (Subtype.ext hw)
  -- The original projections identify the lifted core simplex with s.
  have ht : t.val = s := Types.ext_of_isPullback (sq.app n)
    (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
  exact ht ▸ t.property

include sq hp in
/-- For a pullback of quasicategories along an isofibration, the two
projection functors on homotopy categories jointly detect isomorphisms. -/
theorem isIso_iff_of_isPullback_of_quasicategoryIsofibrations
    {x y : P.HomotopyCategory} (u : x ⟶ y) :
    IsIso u ↔ IsIso ((mapHomotopyCategory a).map u) ∧
      IsIso ((mapHomotopyCategory b).map u) := by
  constructor
  · intro h
    exact ⟨(mapHomotopyCategory a).map_isIso u, (mapHomotopyCategory b).map_isIso u⟩
  · rintro ⟨ha, hb⟩
    let : InnerFibration p := ((quasicategoryIsofibrations_iff _).mp hp).1
    let : E.Quasicategory := quasicategory_of_innerFibration p
    have ha' := quasicategoryIsofibrations.of_isPullback sq.flip hp
    let : InnerFibration a := ((quasicategoryIsofibrations_iff _).mp ha').1
    let : P.Quasicategory := quasicategory_of_innerFibration a
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom (X := P) u
    exact (edge_mem_equivalenceCore_iff_isIso_homMk e).mp
      (mem_equivalenceCore_of_isPullback sq hp e.edge
        ((edge_mem_equivalenceCore_iff_isIso_homMk (e.map a)).mpr ha)
        ((edge_mem_equivalenceCore_iff_isIso_homMk (e.map b)).mpr hb))

end LeanFormalizations.Quasicategories
