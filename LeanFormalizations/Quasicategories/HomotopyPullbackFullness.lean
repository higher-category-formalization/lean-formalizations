module

public import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
public import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.EqToHom

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Fullness for homotopy categories of simplicial pullbacks

The arrow-lifting step of Riehl–Verity, *Elements of ∞-Category Theory*,
Lemma 3.1.5, as used in Proposition 3.6.2. An inner fibration suffices
for this step. For fixed pullback vertices, the two specified arrows
need only agree in the base homotopy category after endpoint transport.
Correct the representative on the fibration leg, then lift the pair
in degree one and check its endpoints in degree zero.

We use Mathlib's
[`Edge.ofEq`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CompStruct.lean#L112-L145)
by Joël Riou and Arnoud van der Leer (copyright (c) 2025 Joël Riou),
[`mapHomotopyCategory`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L539-L604)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario
Carneiro and Emily Riehl),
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

/-- Transporting an edge along vertex equalities gives the corresponding
commuting square of arrows in the homotopy category. -/
theorem homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (e : Edge x y) (h : x = x') (k : y = y') :
    eqToHom (congrArg HomotopyCategory.mk h) ≫ HomotopyCategory.homMk (e.ofEq h k) =
      HomotopyCategory.homMk e ≫ eqToHom (congrArg HomotopyCategory.mk k) := by
  subst x' y'
  exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {P A E B : SSet.{u}} {a : P ⟶ A} {b : P ⟶ E} {f : A ⟶ B} {p : E ⟶ B}
  (sq : IsPullback a b f p)

include sq in
/-- The vertex equality induced by the commutative square of a pullback. -/
theorem pullback_vertex_eq (z : P _⦋0⦌) :
    f.app _ (a.app _ z) = p.app _ (b.app _ z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) z

include sq in
/-- Strictly compatible edges lift between the given pullback vertices.
This gluing step works for arbitrary simplicial sets. -/
theorem exists_edge_of_isPullback {x y : P _⦋0⦌}
    (d : Edge (a.app _ x) (a.app _ y)) (e : Edge (b.app _ x) (b.app _ y))
    (h : (d.map f).edge = (e.map p).edge) :
    ∃ t : Edge x y, t.map a = d ∧ t.map b = e := by
  obtain ⟨s, ha, hb⟩ := Types.exists_of_isPullback (sq.app (op ⦋1⦌)) d.edge e.edge h
  have src : P.δ 1 s = x := by
    apply Types.ext_of_isPullback (sq.app (op ⦋0⦌))
    · exact (δ_naturality_apply a 1 s).trans ((congrArg (A.δ 1) ha).trans d.src_eq)
    · exact (δ_naturality_apply b 1 s).trans ((congrArg (E.δ 1) hb).trans e.src_eq)
  have tgt : P.δ 0 s = y := by
    apply Types.ext_of_isPullback (sq.app (op ⦋0⦌))
    · exact (δ_naturality_apply a 0 s).trans ((congrArg (A.δ 0) ha).trans d.tgt_eq)
    · exact (δ_naturality_apply b 0 s).trans ((congrArg (E.δ 0) hb).trans e.tgt_eq)
  exact ⟨Edge.mk s src tgt, Edge.ext ha, Edge.ext hb⟩

/-- Fullness at the fixed vertices of a pullback along an inner fibration.
The endpoint identifications are induced by the actual pullback square,
and the lifted arrow projects to both specified arrows in the homotopy categories. -/
theorem exists_hom_of_isPullback_of_innerFibration
    [A.Quasicategory] [E.Quasicategory] [B.Quasicategory] [InnerFibration p]
    {x y : P _⦋0⦌}
    (α : HomotopyCategory.mk (a.app _ x) ⟶ HomotopyCategory.mk (a.app _ y))
    (ε : HomotopyCategory.mk (b.app _ x) ⟶ HomotopyCategory.mk (b.app _ y))
    (h : (mapHomotopyCategory f).map α ≫
          eqToHom (congrArg HomotopyCategory.mk (pullback_vertex_eq sq y)) =
        eqToHom (congrArg HomotopyCategory.mk (pullback_vertex_eq sq x)) ≫
          (mapHomotopyCategory p).map ε) :
    ∃ t : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y,
      (mapHomotopyCategory a).map t = α ∧ (mapHomotopyCategory b).map t = ε := by
  obtain ⟨d, rfl⟩ := exists_edge_of_homotopyCategory_hom (X := A) α
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom (X := E) ε
  let k := (d.map f).ofEq (pullback_vertex_eq sq x) (pullback_vertex_eq sq y)
  have he : HomotopyCategory.homMk (e.map p) = HomotopyCategory.homMk k := by
    apply (cancel_epi (eqToHom (congrArg HomotopyCategory.mk (pullback_vertex_eq sq x)))).1
    exact h.symm.trans (homMk_ofEq (d.map f) _ _).symm
  obtain ⟨e', hp, hε⟩ := exists_edge_representative_of_innerFibration p e k he
  obtain ⟨t, ht, ht'⟩ := exists_edge_of_isPullback sq d e' (congrArg Edge.edge hp.symm)
  exact ⟨HomotopyCategory.homMk t, congrArg HomotopyCategory.homMk ht,
    (congrArg HomotopyCategory.homMk ht').trans hε⟩

end LeanFormalizations.Quasicategories
