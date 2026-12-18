module

public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Detecting equivalences by restriction on vertices

Restriction of a functor space along a simplicial map surjective on vertices
reflects isomorphisms in the ordinary homotopy category. In particular, a
homotopy on a positive-dimensional simplex is an equivalence if its
restriction to the boundary is an equivalence, as used in HTT Lemma 2.4.6.3.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-- Evaluating a restricted diagram at a vertex is exactly evaluation of the
original diagram at its image vertex. -/
theorem evaluation_precomposition {A B : SSet.{u}} (X : SSet.{u}) (i : A ⟶ B) (a : A _⦋0⦌) :
    (pre i).app X ≫ evaluation A X a = evaluation B X (i.app (op ⦋0⦌) a) := by
  calc
    _ = lift (SSet.const a) ((pre i).app X) ≫ (ihom.ev A).app X := by
      rw [evaluation, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    _ = lift (SSet.const a) (𝟙 ((ihom B).obj X)) ≫ (A ◁ (pre i).app X ≫ (ihom.ev A).app X) := by
      rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
    _ = _ := by
      rw [id_tensor_pre_app_comp_ev, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
      rfl

/-- Precomposition by a map surjective on vertices reflects isomorphisms of
morphisms in the ordinary homotopy category of the actual internal Hom. -/
theorem reflectsIsomorphisms_mapHomotopyCategory_pre_of_surjective_vertices {A B X : SSet.{u}}
    [X.Quasicategory] (i : A ⟶ B) (hi : Function.Surjective (i.app (op ⦋0⦌))) :
    (mapHomotopyCategory ((pre i).app X)).ReflectsIsomorphisms := by
  constructor
  intro v w f hf
  apply (isIso_iff f).2
  intro b
  obtain ⟨a, rfl⟩ := hi b
  have hcomp : mapHomotopyCategory ((pre i).app X ≫ evaluation A X a) =
      mapHomotopyCategory ((pre i).app X) ⋙ mapHomotopyCategory (evaluation A X a) :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  rw [← evaluation_precomposition X i a, hcomp]
  change IsIso ((mapHomotopyCategory (evaluation A X a)).map
    ((mapHomotopyCategory ((pre i).app X)).map f))
  infer_instance

/-- Restricting diagrams to the boundary of a positive-dimensional simplex
reflects equivalences of those diagrams. -/
theorem reflectsIsomorphisms_mapHomotopyCategory_boundary_pre {X : SSet.{u}}
    [X.Quasicategory] (n : ℕ) :
    (mapHomotopyCategory ((pre (boundary (n + 1)).ι).app X)).ReflectsIsomorphisms := by
  apply reflectsIsomorphisms_mapHomotopyCategory_pre_of_surjective_vertices
  intro v
  have hv : v ∈ (boundary.{u} (n + 1)).obj (op ⦋0⦌) := by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    trivial
  exact ⟨⟨v, hv⟩, rfl⟩

end LeanFormalizations.Quasicategories.PointwiseIsomorphisms
