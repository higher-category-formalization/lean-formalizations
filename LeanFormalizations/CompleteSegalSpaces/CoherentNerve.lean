module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Whiskering

/-!
# The bisimplicial nerve with ordinal groupoid weights

The simplicial set in horizontal degree `m` of the nerve of `A` records
maps from ordinal groupoid nerves into the exponential of `A` by the
standard simplex. By uncurrying, its bidegree `(m,n)` consists of maps
from `Δ[m] × I[n]` into `A`, as in Riehl–Verity, *Elements of ∞-Category
Theory*, Proposition E.2.2(ii). This is the construction on ambient
simplicial sets and simplicial spaces.
-/

@[expose] public section

open CategoryTheory Functor MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Send a finite ordinal to the nerve of the codiscrete groupoid on its vertices.
Ordinal maps act by the corresponding functions of vertices. -/
def ordinalGroupoidNerve : SimplexCategory ⥤ SSet.{u} :=
  ({ obj := fun n ↦ ULift.{u} (Fin (n.len + 1))
     map := fun f ↦ ↾fun v ↦ ULift.up (f.toOrderHom v.down) } : SimplexCategory ⥤ Type u) ⋙
    Codiscrete.functorToCat ⋙ nerveFunctor

/-- The ambient bisimplicial nerve `A ↦ ((m,n) ↦ Hom(Δ[m] × I[n], A))`. -/
def coherentNerve : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (SSet.stdSimplex.op ⋙ internalHom ⋙
    (whiskeringRight _ _ _).obj (yoneda ⋙ (whiskeringLeft _ _ _).obj ordinalGroupoidNerve.op)).flip

/-- A simplex of the coherent nerve is a map out of the two weights. -/
def coherentNerveSimplexEquiv (A : SSet.{u}) (m n : SimplexCategory) :
    ((coherentNerve.obj A).obj (op m)).obj (op n) ≃
      (SSet.stdSimplex.obj m ⊗ ordinalGroupoidNerve.obj n ⟶ A) :=
  ((ihom.adjunction (SSet.stdSimplex.obj m)).homEquiv _ _).symm

/-- Horizontal operators precompose on the standard-simplex factor. -/
theorem coherentNerveSimplexEquiv_horizontal (A : SSet.{u}) {m m' : SimplexCategory}
    (θ : m' ⟶ m) (n : SimplexCategory)
    (x : ((coherentNerve.obj A).obj (op m)).obj (op n)) :
    coherentNerveSimplexEquiv A m' n (((coherentNerve.obj A).map θ.op).app (op n) x) =
      (SSet.stdSimplex.map θ ▷ ordinalGroupoidNerve.obj n) ≫ coherentNerveSimplexEquiv A m n x := by
  change ordinalGroupoidNerve.obj n ⟶ (ihom (SSet.stdSimplex.obj m)).obj A at x
  change uncurry (x ≫ (pre (SSet.stdSimplex.map θ)).app A) =
    (SSet.stdSimplex.map θ ▷ ordinalGroupoidNerve.obj n) ≫ uncurry x
  rw [uncurry_pre_app]

/-- Vertical operators precompose on the ordinal-groupoid factor. -/
theorem coherentNerveSimplexEquiv_vertical (A : SSet.{u}) (m : SimplexCategory)
    {n n' : SimplexCategory} (θ : n' ⟶ n)
    (x : ((coherentNerve.obj A).obj (op m)).obj (op n)) :
    coherentNerveSimplexEquiv A m n' (((coherentNerve.obj A).obj (op m)).map θ.op x) =
      (SSet.stdSimplex.obj m ◁ ordinalGroupoidNerve.map θ) ≫ coherentNerveSimplexEquiv A m n x := by
  change ordinalGroupoidNerve.obj n ⟶ (ihom (SSet.stdSimplex.obj m)).obj A at x
  exact uncurry_natural_left (ordinalGroupoidNerve.map θ) x

/-- A map of target simplicial sets acts on the nerve by postcomposition. -/
theorem coherentNerveSimplexEquiv_map {A B : SSet.{u}} (f : A ⟶ B) (m n : SimplexCategory)
    (x : ((coherentNerve.obj A).obj (op m)).obj (op n)) :
    coherentNerveSimplexEquiv B m n (((coherentNerve.map f).app (op m)).app (op n) x) =
      coherentNerveSimplexEquiv A m n x ≫ f :=
  uncurry_natural_right x f

-- In bidegree (1,1) the projection to the walking arrow is a simplex of its nerve.
example : ∃ x : ((coherentNerve.obj (Δ[1] : SSet.{0})).obj (op ⦋1⦌)).obj (op ⦋1⦌),
    coherentNerveSimplexEquiv (Δ[1] : SSet.{0}) ⦋1⦌ ⦋1⦌ x =
      CartesianMonoidalCategory.fst (Δ[1] : SSet.{0}) (ordinalGroupoidNerve.obj ⦋1⦌) :=
  (coherentNerveSimplexEquiv (Δ[1] : SSet.{0}) ⦋1⦌ ⦋1⦌).surjective _

end LeanFormalizations.CompleteSegalSpaces
