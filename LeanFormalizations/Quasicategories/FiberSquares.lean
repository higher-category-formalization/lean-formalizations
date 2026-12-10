module

public import LeanFormalizations.Quasicategories.LimitCones
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Fiber and cofiber squares

The cospan is the outer horn `Λ[2, 2]` with legs `0 ⟶ 2` and `1 ⟶ 2`.
A cone on it presents a square with the cone tip in the upper-left corner and vertex `1`
of the horn in the lower-left corner. Dually, the span `Λ[2, 0]` has legs `0 ⟶ 1` and
`0 ⟶ 2`. A cocone has its tip in the lower-right corner and vertex `2` in the lower-left
corner. The join extension includes the coherence of the square.

Sources are Lurie, *Higher Algebra*, Definitions 1.1.1.4 and 1.1.1.6; Cnossen,
*Stable Homotopy Theory and Higher Algebra*, Definitions 1.7.16 and 4.1.5; and Barwick,
*On the Algebraic K-theory of Higher Categories*, Definition 2.5 for the pushout shape.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X : SSet.{u}}

/-- The cone is a fiber square when the second source of the cospan is zero and the cone is limiting. -/
def IsFiberSquare (p : (Λ[2, 2] : SSet.{u}) ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) : Prop :=
  IsZero X (p.app (op ⦋0⦌) (SSet.horn.const 0 2 1 (op ⦋0⦌))) ∧ IsLimitCone p c

/-- The cocone is a cofiber square when the second target of the span is zero and the cocone is colimiting. -/
def IsCofiberSquare (p : (Λ[2, 0] : SSet.{u}) ⟶ X) (c : (joinExtensions p) _⦋0⦌) : Prop :=
  IsZero X (p.app (op ⦋0⦌) (SSet.horn.const 0 0 2 (op ⦋0⦌))) ∧ IsColimitCocone p c

/-- Every cone on the cospan has a comparison to the fiber cone. -/
theorem IsFiberSquare.exists_comparison {p : (Λ[2, 2] : SSet.{u}) ⟶ X}
    {c : (leftJoinExtensions p) _⦋0⦌} (hc : IsFiberSquare p c)
    (s : (leftJoinExtensions p) _⦋0⦌) :
    ∃ e : (leftJoinExtensions p) _⦋1⦌,
      (leftJoinExtensions p).δ 1 e = s ∧ (leftJoinExtensions p).δ 0 e = c :=
  hc.2.exists_comparison s

/-- The cofiber cocone has a comparison to every cocone on the span. -/
theorem IsCofiberSquare.exists_comparison {p : (Λ[2, 0] : SSet.{u}) ⟶ X}
    {c : (joinExtensions p) _⦋0⦌} (hc : IsCofiberSquare p c)
    (s : (joinExtensions p) _⦋0⦌) :
    ∃ e : (joinExtensions p) _⦋1⦌,
      (joinExtensions p).δ 1 e = c ∧ (joinExtensions p).δ 0 e = s :=
  hc.2.exists_comparison s

-- The cospan leg out of the zero corner goes from vertex 1 to vertex 2.
example :
    let H : SSet.{u} := Λ[2, 2]
    let e : H _⦋1⦌ := SSet.horn.edge 2 2 1 2 (by decide) (by decide)
    H.δ 1 e = SSet.horn.const 0 2 1 (op ⦋0⦌) ∧
      H.δ 0 e = SSet.horn.const 0 2 2 (op ⦋0⦌) := by
  constructor <;> apply Subtype.ext <;> apply SSet.stdSimplex.ext <;> intro j
  all_goals (fin_cases j; decide)

-- The span leg into the zero corner goes from vertex 0 to vertex 2.
example :
    let H : SSet.{u} := Λ[2, 0]
    let e : H _⦋1⦌ := SSet.horn.edge 2 0 0 2 (by decide) (by decide)
    H.δ 1 e = SSet.horn.const 0 0 0 (op ⦋0⦌) ∧
      H.δ 0 e = SSet.horn.const 0 0 2 (op ⦋0⦌) := by
  constructor <;> apply Subtype.ext <;> apply SSet.stdSimplex.ext <;> intro j
  all_goals (fin_cases j; decide)

end LeanFormalizations.Quasicategories
