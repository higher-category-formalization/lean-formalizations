module

public import LeanFormalizations.Quasicategories.EquivalenceCore
public import LeanFormalizations.Quasicategories.FunctionSpaceEquivalenceCore
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The subcomplex of invertible diagrams

Cisinski 3.5.7 defines a subcomplex of the internal Hom by exchanging the
diagram and simplex parameters and requiring the resulting map to land in
the equivalence core. The subcomplex uses the actual internal Hom and
the actual core inclusion.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet BraidedCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Exchange the two variables of a map to a simplicial internal Hom. -/
@[expose]
noncomputable def internalHomTranspose {A B X : SSet.{u}} (f : A ⟶ (ihom B).obj X) :
    B ⟶ (ihom A).obj X :=
  curry ((β_ A B).hom ≫ uncurry f)

/-- Exchanging the two variables twice recovers the original map. -/
@[simp]
theorem internalHomTranspose_twice {A B X : SSet.{u}} (f : A ⟶ (ihom B).obj X) :
    internalHomTranspose (internalHomTranspose f) = f := by
  simp [internalHomTranspose, ← Category.assoc]

/-- Restricting the parameter becomes precomposition in the internal Hom after transposing. -/
theorem internalHomTranspose_restrict {A A' B X : SSet.{u}} (i : A' ⟶ A)
    (f : A ⟶ (ihom B).obj X) :
    internalHomTranspose (i ≫ f) = internalHomTranspose f ≫ (pre i).app X := by
  simp only [internalHomTranspose, uncurry_natural_left, curry_pre_app, ← Category.assoc]
  rw [braiding_naturality_left]

/-- The subcomplex `h(B, X)` of diagrams whose transpose in each simplex degree
factors through the equivalence core. -/
noncomputable def invertibleDiagramIhom (B X : SSet.{u}) : ((ihom B).obj X).Subcomplex where
  obj d := { σ | ∃ g : B ⟶ (equivalenceCore ((ihom (stdSimplex.obj d.unop)).obj X) : SSet.{u}),
    g ≫ (equivalenceCore ((ihom (stdSimplex.obj d.unop)).obj X)).ι =
      internalHomTranspose (yonedaEquiv.symm σ) }
  map {d e} i σ := by
    rintro ⟨g, hg⟩
    let j := stdSimplex.{u}.map i.unop
    refine ⟨g ≫ equivalenceCoreMap ((pre j).app X), ?_⟩
    have hYoneda : j ≫ yonedaEquiv.symm σ =
        yonedaEquiv.symm (((ihom B).obj X).map i σ) := by
      simpa only [j, Quiver.Hom.op_unop] using SSet.yonedaEquiv_symm_naturality_left i.unop σ
    rw [← hYoneda, internalHomTranspose_restrict, Category.assoc, equivalenceCoreMap_ι,
      ← Category.assoc, hg]

/-- A simplex of an internal Hom belongs to `h(B, X)` exactly when its actual transpose
factors through the equivalence core. -/
theorem mem_invertibleDiagramIhom_iff {B X : SSet.{u}} {n : SimplexCategory}
    (σ : ((ihom B).obj X).obj (op n)) :
    σ ∈ (invertibleDiagramIhom B X).obj (op n) ↔
      ∃ g : B ⟶ (equivalenceCore ((ihom (stdSimplex.obj n)).obj X) : SSet.{u}),
        g ≫ (equivalenceCore ((ihom (stdSimplex.obj n)).obj X)).ι =
          internalHomTranspose (yonedaEquiv.symm σ) :=
  Iff.rfl

/-- The same membership test expressed as containment of the transpose's simplicial range. -/
theorem mem_invertibleDiagramIhom_iff_range_le {B X : SSet.{u}} {n : SimplexCategory}
    (σ : ((ihom B).obj X).obj (op n)) :
    σ ∈ (invertibleDiagramIhom B X).obj (op n) ↔
      Subcomplex.range (internalHomTranspose (yonedaEquiv.symm σ)) ≤
        equivalenceCore ((ihom (stdSimplex.obj n)).obj X) := by
  rw [mem_invertibleDiagramIhom_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [← hg]
    rintro _ _ ⟨z, rfl⟩
    exact (g.app _ z).property
  · intro h
    exact ⟨Subcomplex.lift _ h, Subcomplex.lift_ι _ h⟩

/-- For a quasicategory target, membership is the pointwise core condition of
Cisinski 3.5.7: at every vertex of the parameter simplex, the resulting map
from the diagram has range in the target's equivalence core. -/
theorem mem_invertibleDiagramIhom_iff_pointwise_range_le {B X : SSet.{u}} [X.Quasicategory]
    {n : SimplexCategory} (σ : ((ihom B).obj X).obj (op n)) :
    σ ∈ (invertibleDiagramIhom B X).obj (op n) ↔
      ∀ a : (stdSimplex.obj n : SSet.{u}) _⦋0⦌,
        Subcomplex.range (internalHomTranspose (yonedaEquiv.symm σ) ≫
          PointwiseIsomorphisms.evaluation (stdSimplex.obj n) X a) ≤ equivalenceCore X := by
  rw [mem_invertibleDiagramIhom_iff_range_le, equivalenceCore_ihom_eq_iInf_evaluation_preimage,
    le_iInf_iff]
  simp only [Subcomplex.range_comp, Subcomplex.image_le_iff]

end LeanFormalizations.Quasicategories
