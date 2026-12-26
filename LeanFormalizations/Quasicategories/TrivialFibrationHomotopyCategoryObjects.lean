module

public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
public import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Surjective equivalences induced by trivial fibrations

Riehl–Verity, Exercise 1.1.ix, *Elements of ∞-Category Theory*,
printed p. 14. Separate the literal object-surjectivity assertion, which
does not require quasicategories, from the joint surjective-equivalence
assertion for trivial fibrations between quasicategories.
-/

public section

open CategoryTheory MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

/-- Every object, not merely every isomorphism class, lifts along the
ordinary homotopy functor of a map with right lifting against all monos. -/
theorem surjective_obj_mapHomotopyCategory_of_rlp_monomorphisms
    {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    Function.Surjective (mapHomotopyCategory p).obj := by
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  intro y
  obtain ⟨v, rfl⟩ := (HomotopyCategory.objEquiv (X := Y)).symm.surjective y
  refine ⟨HomotopyCategory.mk (s.app (op ⦋0⦌) v), ?_⟩
  rw [mapHomotopyCategory_obj_mk]
  change HomotopyCategory.mk ((s ≫ p).app (op ⦋0⦌) v) = HomotopyCategory.mk v
  have h := congrArg (fun q : Y ⟶ Y => q.app (op ⦋0⦌) v) hs
  exact congrArg HomotopyCategory.mk h

/-- Exercise 1.1.ix: the actual functor induced by a map lifting against
all monomorphisms between quasicategories is an object-surjective equivalence. -/
theorem surjective_equivalence_mapHomotopyCategory_of_rlp_monomorphisms
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) :
    Function.Surjective (mapHomotopyCategory p).obj ∧
      (mapHomotopyCategory p).IsEquivalence :=
  ⟨surjective_obj_mapHomotopyCategory_of_rlp_monomorphisms hp,
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms hp)⟩

/-- The hypothesis is exactly the boundary-inclusion lifting condition
in Definition 1.1.25. -/
theorem surjective_equivalence_mapHomotopyCategory_of_boundary_rlp
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : modelCategoryQuillen.I.{u}.rlp p) :
    Function.Surjective (mapHomotopyCategory p).obj ∧
      (mapHomotopyCategory p).IsEquivalence := by
  rw [← rlp_monomorphisms] at hp
  exact surjective_equivalence_mapHomotopyCategory_of_rlp_monomorphisms hp

/-- The equivalent categorical-fibration and categorical-equivalence
description of the trivial fibration gives the same conclusion. -/
theorem surjective_equivalence_mapHomotopyCategory_of_categoricalTrivialFibration
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : (categoricalFibrations.{u} ⊓ categoricalEquivalences) p) :
    Function.Surjective (mapHomotopyCategory p).obj ∧
      (mapHomotopyCategory p).IsEquivalence := by
  rw [categoricalFibrations_inf_categoricalEquivalences] at hp
  exact surjective_equivalence_mapHomotopyCategory_of_rlp_monomorphisms hp

end SSet
