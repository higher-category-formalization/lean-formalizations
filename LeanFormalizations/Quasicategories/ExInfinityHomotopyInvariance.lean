module

public import LeanFormalizations.Quasicategories.ExInfinityHomotopyGroups

/-!
# Invariance of homotopy groups of simplicial sets

Cisinski Corollary 3.8.7. Apply the actual Ex∞ map and identify the image
basepoint by naturality of the unit. The original homotopy group map is an
isomorphism in every positive degree for a Kan–Quillen weak homotopy equivalence.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SimplicialLoopSpaces

universe u

noncomputable section

/-- The actual Ex∞ map sends the original unit vertex to the unit vertex
at the image point. -/
theorem exInfinity_map_app_unit_vertex {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (exInfinity.map f).app (op ⦋0⦌) ((exInfinityUnit.app X).app (op ⦋0⦌) x) =
      (exInfinityUnit.app Y).app (op ⦋0⦌) (f.app (op ⦋0⦌) x) := by
  simpa only [exInfinityVertexEquiv_apply] using (exInfinityVertexEquiv_naturality f x).symm

private def homotopyGroupBasepointIso {X : SSet.{u}} [X.KanComplex] {x y : X _⦋0⦌}
    (h : x = y) (n : ℕ) : homotopyGroup x n ≃* homotopyGroup y n := by
  subst y
  exact MulEquiv.refl _

private theorem homotopyGroupBasepointIso_apply {X : SSet.{u}} [X.KanComplex] {x y : X _⦋0⦌}
    (h : x = y) (n : ℕ) (a : homotopyGroup x n) :
    homotopyGroupBasepointIso h n a =
      cast (congrArg (fun z : X _⦋0⦌ ↦ homotopyGroup z n) h) a := by
  subst y
  rfl

/-- The map in degree `n + 1` induced by an arbitrary simplicial map, with the
target group based at the unit image of the specified image vertex. -/
def exInfinityHomotopyGroupMap {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    exInfinityHomotopyGroup x n →* exInfinityHomotopyGroup (f.app _ x) n := by
  letI := kanComplex_exInfinity X
  letI := kanComplex_exInfinity Y
  let x' := (exInfinityUnit.app X).app (op ⦋0⦌) x
  exact (homotopyGroupBasepointIso (exInfinity_map_app_unit_vertex f x) n).toMonoidHom.comp
    (homotopyGroupMap (exInfinity.map f) x' n)

/-- The induced homomorphism is the component map of the actual iterated
based Ex∞ map, with its target vertex identified by unit naturality. -/
theorem exInfinityHomotopyGroupMap_apply {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ)
    (a : exInfinityHomotopyGroup x n) :
    exInfinityHomotopyGroupMap f x n a =
      cast (congrArg (fun y : (exInfinity.obj Y) _⦋0⦌ ↦ homotopyGroup y n)
        (exInfinity_map_app_unit_vertex f x))
        (mapπ₀ (iteratedLoopMap (exInfinity.map f)
          ((exInfinityUnit.app X).app (op ⦋0⦌) x) (n + 1)) a) := by
  let := kanComplex_exInfinity X
  let := kanComplex_exInfinity Y
  let x' := (exInfinityUnit.app X).app (op ⦋0⦌) x
  change homotopyGroupBasepointIso (exInfinity_map_app_unit_vertex f x) n
    (homotopyGroupMap (exInfinity.map f) x' n a) = _
  exact (homotopyGroupBasepointIso_apply _ n _).trans
    (congrArg _ (homotopyGroupMap_apply (exInfinity.map f) x' n a))

/-- Cisinski Corollary 3.8.7. The induced map of the original groups in
degree `n + 1` is a multiplicative equivalence. -/
def exInfinityHomotopyGroupIso {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : KanQuillen.weakHomotopyEquivalences f) (x : X _⦋0⦌) (n : ℕ) :
    exInfinityHomotopyGroup x n ≃* exInfinityHomotopyGroup (f.app _ x) n := by
  letI := kanComplex_exInfinity X
  letI := kanComplex_exInfinity Y
  let x' := (exInfinityUnit.app X).app (op ⦋0⦌) x
  let e := homotopyGroupIso (exInfinity.map f)
    (categoricalEquivalences_exInfinity_map_of_weakHomotopyEquivalences f hf) x' n
  exact e.trans (homotopyGroupBasepointIso (exInfinity_map_app_unit_vertex f x) n)

/-- The isomorphism computes the same induced homomorphism. -/
theorem exInfinityHomotopyGroupIso_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : KanQuillen.weakHomotopyEquivalences f) (x : X _⦋0⦌) (n : ℕ)
    (a : exInfinityHomotopyGroup x n) :
    exInfinityHomotopyGroupIso f hf x n a = exInfinityHomotopyGroupMap f x n a := by
  let := kanComplex_exInfinity X
  let := kanComplex_exInfinity Y
  let x' := (exInfinityUnit.app X).app (op ⦋0⦌) x
  have h := categoricalEquivalences_exInfinity_map_of_weakHomotopyEquivalences f hf
  let e := homotopyGroupBasepointIso (exInfinity_map_app_unit_vertex f x) n
  change e (homotopyGroupIso (exInfinity.map f) h x' n a) =
    e (homotopyGroupMap (exInfinity.map f) x' n a)
  exact congrArg e ((homotopyGroupIso_apply (exInfinity.map f) h x' n a).trans
    (homotopyGroupMap_apply (exInfinity.map f) x' n a).symm)

end

end LeanFormalizations.Quasicategories.SimplicialLoopSpaces
