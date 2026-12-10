module

public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

/-!
# Zero edges and pointed right mapping simplicial sets

A specified zero vertex provides an edge into it and an edge out of it.
An inner horn filler supplies their composite and the corresponding
composition triangle. This edge selects a vertex in the right mapping
simplicial set. See Lurie, *Higher Algebra*, Definition 1.1.1.6, and
Cnossen, *Stable Homotopy Theory and Higher Algebra*, Definition 4.1.5
and Lemma 4.1.7.
-/

@[expose] public section

open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X : SSet.{u}}

/-- An actual edge from `x` to `y` factoring through `z` by a composition triangle. -/
structure ZeroEdgeFactorization (x z y : X _⦋0⦌) where
  toZero : SSet.Edge x z
  fromZero : SSet.Edge z y
  edge : SSet.Edge x y
  triangle : SSet.Edge.CompStruct toZero fromZero edge

/-- Choose a zero edge and its factorization through a specified zero vertex. -/
noncomputable def zeroEdgeFactorization [X.Quasicategory] {z : X _⦋0⦌}
    (hz : IsZero X z) (x y : X _⦋0⦌) : ZeroEdgeFactorization x z y :=
  let toZero := IsFinal.exists_hom hz.2 x
  let fromZero := IsInitial.exists_hom hz.1 y
  let f := SSet.Edge.mk toZero.choose toZero.choose_spec.1 toZero.choose_spec.2
  let g := SSet.Edge.mk fromZero.choose fromZero.choose_spec.1 fromZero.choose_spec.2
  ⟨f, g, SSet.Edge.ofTruncated (f.toTruncated.comp g.toTruncated),
    SSet.Edge.CompStruct.ofTruncated (f.toTruncated.compStruct g.toTruncated)⟩

/-- The vertex of the right mapping simplicial set given by the chosen zero edge. -/
noncomputable def rightMappingSpaceZeroVertex [X.Quasicategory] {z : X _⦋0⦌}
    (hz : IsZero X z) (x y : X _⦋0⦌) : (rightMappingSpace x y) _⦋0⦌ :=
  (rightMappingSpaceVertexEquiv x y).symm (zeroEdgeFactorization hz x y).edge

@[simp]
theorem rightMappingSpaceVertexEquiv_zeroVertex [X.Quasicategory] {z : X _⦋0⦌}
    (hz : IsZero X z) (x y : X _⦋0⦌) :
    rightMappingSpaceVertexEquiv x y (rightMappingSpaceZeroVertex hz x y) =
      (zeroEdgeFactorization hz x y).edge :=
  (rightMappingSpaceVertexEquiv x y).apply_symm_apply _

end LeanFormalizations.Quasicategories
