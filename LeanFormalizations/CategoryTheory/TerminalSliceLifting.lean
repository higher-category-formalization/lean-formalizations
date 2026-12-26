module

public import Mathlib.CategoryTheory.LiftingProperties.Over
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Lifting against terminal arrows in a slice

A square against a structure map `X ⟶ S` is a square against the terminal projection in
`Over S` once its bottom map supplies the structure on the codomain of the test map.
This is the translation used to apply the small object argument in a fixed slice in the
proof of [HTT Proposition 3.1.3.7(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=176).
-/

public section

open CategoryTheory Limits

universe u v

namespace LeanFormalizations.CategoryTheory

variable {C : Type v} [Category.{u} C] {S A B : C}

/-- A lift against the terminal projection in the slice gives a lift of a square with the
same bottom map in the underlying category. -/
theorem hasLift_of_hasLiftingProperty_terminalOver {X : Over S}
    {j : A ⟶ B} {a : A ⟶ X.left} {b : B ⟶ S} (sq : CommSq a j X.hom b)
    (h : HasLiftingProperty (Over.homMk j rfl : Over.mk (j ≫ b) ⟶ Over.mk b) (terminal.from X)) :
    sq.HasLift := by
  let top : Over.mk (j ≫ b) ⟶ X := Over.homMk a sq.w
  let cell : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
  let square : CommSq top cell (terminal.from X) (terminal.from (Over.mk b)) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨lift⟩ := (h.sq_hasLift square).exists_lift
  exact CommSq.HasLift.mk' ⟨lift.l.left, congrArg Over.Hom.left lift.fac_left, Over.w lift.l⟩

/-- The right lifting property against a map in the underlying category is equivalent to
the terminal lifting tests against that map equipped with every bottom map to the base. -/
theorem hasLiftingProperty_terminalOver_iff (X : Over S) (j : A ⟶ B) :
    (∀ b : B ⟶ S,
      HasLiftingProperty (Over.homMk j rfl : Over.mk (j ≫ b) ⟶ Over.mk b) (terminal.from X)) ↔
      HasLiftingProperty j X.hom := by
  constructor
  · intro h
    exact ⟨fun {_ b} sq ↦ hasLift_of_hasLiftingProperty_terminalOver sq (h b)⟩
  · intro h b
    let cell : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
    let target := Over.mkIdTerminal (X := S)
    have : HasLiftingProperty cell.left (target.from X).left := by
      rw [show (target.from X).left = X.hom from Over.mkIdTerminal_from_left X]
      exact h
    have : HasLiftingProperty cell (target.from X) := HasLiftingProperty.over _ _
    let e := target.uniqueUpToIso (terminalIsTerminal (C := Over S))
    have he : terminal.from X = target.from X ≫ e.hom := terminal.hom_ext _ _
    rw [he]
    change HasLiftingProperty cell (target.from X ≫ e.hom)
    infer_instance

end LeanFormalizations.CategoryTheory
