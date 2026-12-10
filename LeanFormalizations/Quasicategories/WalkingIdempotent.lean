module

public import Mathlib.Algebra.Group.ULift
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.CategoryTheory.SingleObj

/-!
# The walking idempotent

The simplicial set `Idem` of HTT Remark 4.4.5.3 is the nerve of the
one-object category with a two-element endomorphism monoid. The absorbing
endomorphism defines a cocone on the identity functor, as used in the
right-cone retraction of HTT Lemma 4.4.5.9.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The identity and the distinct idempotent in the walking idempotent. -/
inductive WalkingIdempotentEnd
  | identity
  | idempotent
  deriving DecidableEq

instance : Monoid WalkingIdempotentEnd where
  one := .identity
  mul a b := match a with
    | .identity => b
    | .idempotent => .idempotent
  one_mul _ := rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> rfl

/-- The one-object category with endomorphisms `1` and `e`, where `e * e = e`. -/
abbrev WalkingIdempotent := SingleObj (ULift.{u} WalkingIdempotentEnd)

/-- The simplicial set `Idem` of HTT Remark 4.4.5.3. -/
abbrev Idem : SSet.{u} := nerve WalkingIdempotent.{u}

/-- The ordinary cocone on the identity of the walking idempotent with
component the absorbing endomorphism `e`. -/
def walkingIdempotentCocone :
    𝟭 WalkingIdempotent.{u} ⟶ (Functor.const _).obj (SingleObj.star _) where
  app _ := ⟨WalkingIdempotentEnd.idempotent⟩
  naturality _ _ f := by
    change (ULift.up WalkingIdempotentEnd.idempotent) * f =
      1 * (ULift.up WalkingIdempotentEnd.idempotent)
    rw [one_mul]
    rfl

private def idempotentEdge : Idem.{u} _⦋1⦌ :=
  let x : WalkingIdempotent.{u} := SingleObj.star _
  ComposableArrows.mk₁ (X₀ := x) (X₁ := x) ⟨WalkingIdempotentEnd.idempotent⟩

private def identityEdge : Idem.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (𝟙 (SingleObj.star _))

example : idempotentEdge.{u} ≠ identityEdge.{u} := by
  intro h
  have he := congrArg (fun s : Idem.{u} _⦋1⦌ ↦
    (s.map' 0 1 : ULift.{u} WalkingIdempotentEnd)) h
  exact (by decide : WalkingIdempotentEnd.idempotent ≠ .identity) (congrArg ULift.down he)

end LeanFormalizations.Quasicategories
