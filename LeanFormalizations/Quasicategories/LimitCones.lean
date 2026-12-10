module

public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.JoinExtensions

/-!
# Universal cones and cocones

A cone is a vertex of the overcategory of the diagram, and a cocone is a vertex of its
undercategory. A limit uses finality in the overcategory, and a colimit uses initiality in
the undercategory. See Lurie, *Higher Topos Theory*, Definition 1.2.13.4 and its dual.
For the mapping-space universal properties and their application to squares, see Cnossen,
*Stable Homotopy Theory and Higher Algebra*, Definition 1.7.1 and §1.7.

For example, over the target of the walking arrow `0 ⟶ 1`, the identity at `1` is a
limit cone on the one-vertex diagram. There is a comparison from the arrow `0 ⟶ 1`
to this cone, and none in the reverse direction. Under the source `0`, the identity at
`0` is a colimit cocone, with a comparison to `0 ⟶ 1`.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {K X : SSet.{u}}

/-- A limit cone is a final vertex of the simplicial set of cones on `p`. -/
def IsLimitCone (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) : Prop :=
  IsFinal (leftJoinExtensions p) c

/-- A colimit cocone is an initial vertex of the simplicial set of cocones on `p`. -/
def IsColimitCocone (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) : Prop :=
  IsInitial (joinExtensions p) c

/-- Every cone on `p` has a comparison to the limit cone, in the simplicial set of cones. -/
theorem IsLimitCone.exists_comparison {p : K ⟶ X} {c : (leftJoinExtensions p) _⦋0⦌}
    (hc : IsLimitCone p c) (s : (leftJoinExtensions p) _⦋0⦌) :
    ∃ e : (leftJoinExtensions p) _⦋1⦌,
      (leftJoinExtensions p).δ 1 e = s ∧ (leftJoinExtensions p).δ 0 e = c :=
  IsFinal.exists_hom hc s

/-- The colimit cocone has a comparison to every cocone on `p`, in the simplicial set of cocones. -/
theorem IsColimitCocone.exists_comparison {p : K ⟶ X} {c : (joinExtensions p) _⦋0⦌}
    (hc : IsColimitCocone p c) (s : (joinExtensions p) _⦋0⦌) :
    ∃ e : (joinExtensions p) _⦋1⦌,
      (joinExtensions p).δ 1 e = c ∧ (joinExtensions p).δ 0 e = s :=
  IsInitial.exists_hom hc s

end LeanFormalizations.Quasicategories
