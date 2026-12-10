module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject

/-!
# Simplicial cotensors

The universal map of a simplicial cotensor is the transpose of composition
with its evaluation. This gives the comparison in Riehl–Verity, *Elements
of ∞-Category Theory*, (1.2.7) and Definition A.4.1. The cotensor by the
monoidal unit uses the identity evaluation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The cotensor comparison obtained by composing with evaluation and currying. -/
def cotensorComparison {K : SSet.{v}} {T A : C} (eval : K ⟶ sHom T A) (X : C) :
    sHom X T ⟶ (ihom K).obj (sHom X A) :=
  curry ((β_ K (sHom X T)).hom ≫ sHom X T ◁ eval ≫ sHomComp X T A)

/-- The object and evaluation of a cotensor by a simplicial set, with the universal
property that the canonical comparison is an isomorphism for every source. -/
structure SimplicialCotensor (K : SSet.{v}) (A : C) where
  obj : C
  eval : K ⟶ sHom obj A
  isIso_comparison (X : C) : IsIso (cotensorComparison eval X)

namespace SimplicialCotensor

/-- The simplicial hom isomorphism represented by a cotensor. -/
def homIso {K : SSet.{v}} {A : C} (T : SimplicialCotensor K A) (X : C) :
    sHom X T.obj ≅ (ihom K).obj (sHom X A) :=
  have := T.isIso_comparison X
  asIso (cotensorComparison T.eval X)

/-- The identity evaluation exhibits an object as its cotensor by the
simplicial monoidal unit. -/
def unit (A : C) : SimplicialCotensor (𝟙_ SSet.{v}) A where
  obj := A
  eval := eId SSet A
  isIso_comparison X := by
    simp only [cotensorComparison, braiding_tensorUnit_left, Category.assoc, e_comp_id,
      Category.comp_id]
    have h : curry (λ_ (sHom X A)).hom = (unitNatIso.app (sHom X A)).hom := by
      simp [unitNatIso, curry_eq, Adjunction.id]
    rw [h]
    infer_instance

/-- A simplicial set with a nondegenerate edge admits the unit cotensor in the
simplicially enriched category of simplicial sets. -/
example : SimplicialCotensor (𝟙_ SSet.{v}) (Δ[1] : SSet.{v}) := unit _

end SimplicialCotensor

end

end LeanFormalizations.InfinityCosmos
