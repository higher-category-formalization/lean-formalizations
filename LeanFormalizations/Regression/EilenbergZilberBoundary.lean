import LeanFormalizations

open CategoryTheory Opposite LeanFormalizations
open HomotopicalAlgebra LeanFormalizations.PresheafCylinder

universe u v w

namespace LeanFormalizations.Regression.EilenbergZilberBoundary

variable {A : Type u} [Category.{v} A] (E : EilenbergZilber A)

-- The zero-degree boundary has no maps at any stage.
example {a b : A} (ha : E.degree a = 0) (f : b ⟶ a) :
    ¬ E.boundary a f := by
  rw [E.boundary_eq_bot_of_degree_zero ha]
  intro h
  exact h

-- The positive-degree boundary is an actual mono, not an element predicate
-- substituted for the boundary map.
example (a : A) :
    Mono ((E.boundary a).uliftFunctorInclusion.{w}) ∧
      IsGreatest {S : Sieve a | S ≠ ⊤} (E.boundary a) :=
  ⟨inferInstance, E.boundary_isGreatest_proper a⟩

-- The source corollary applies to arbitrary targets in the presheaf model.
example [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
    {F : Aᵒᵖ ⥤ Type (max w v)} {a : A} {x y : uliftYoneda.{w}.obj a ⟶ F}
    (hx : ¬ E.Nondegenerate F (uliftYonedaEquiv x))
    (hy : ¬ E.Nondegenerate F (uliftYonedaEquiv y))
    (h : I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y) :
    x = y :=
  E.eq_of_degenerate_of_boundaryHomotopic I hx hy h

end LeanFormalizations.Regression.EilenbergZilberBoundary
