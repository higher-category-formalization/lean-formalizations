module

public import LeanFormalizations.Quasicategories.SimplicialLoopMaps
import all LeanFormalizations.Quasicategories.SimplicialLoopSpaces
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts

/-!
# Invariance of the homotopy groups of Kan complexes

Cisinski Corollary 3.8.5. Iterate postcomposition on the strict fixed-endpoint
cylinder fibers at a vertex and its image. The resulting map on components
preserves the original homotopy group multiplication and is bijective.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SimplicialLoopSpaces

universe u

noncomputable section

/-- At each stage the cylinder map sends the chosen identity-loop vertex
to the chosen vertex of the target stage. -/
private def basedIteratedLoopMap {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (n : ℕ) → {g : (iteratedLoop x n).1 ⟶ (iteratedLoop (f.app _ x) n).1 //
      g.app _ (iteratedLoop x n).2 = (iteratedLoop (f.app _ x) n).2}
  | 0 => ⟨f, rfl⟩
  | n + 1 =>
    let g := basedIteratedLoopMap f x n
    ⟨loopMap g.1 g.2, loopMap_basepoint g.1 g.2⟩

/-- Iterate the fixed-endpoint cylinder postcomposition at the specified point
and its image. -/
def iteratedLoopMap {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    (iteratedLoop x n).1 ⟶ (iteratedLoop (f.app _ x) n).1 :=
  (basedIteratedLoopMap f x n).1

theorem iteratedLoopMap_basepoint {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    (iteratedLoopMap f x n).app _ (iteratedLoop x n).2 = (iteratedLoop (f.app _ x) n).2 :=
  (basedIteratedLoopMap f x n).2

theorem iteratedLoopMap_zero {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    iteratedLoopMap f x 0 = f := by
  unfold iteratedLoopMap
  rfl

theorem iteratedLoopMap_succ {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    iteratedLoopMap f x (n + 1) = loopMap (iteratedLoopMap f x n)
      (iteratedLoopMap_basepoint f x n) := by
  unfold iteratedLoopMap
  rfl

/-- The original group in degree `n + 1` inherits the map on components of
the `(n + 1)`st actual based loop space. -/
def homotopyGroupMap {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    homotopyGroup x n →* homotopyGroup (f.app _ x) n := by
  let := iteratedLoop_kan x n
  let := iteratedLoop_kan (f.app _ x) n
  exact fundamentalGroupMap (iteratedLoopMap f x n) (iteratedLoopMap_basepoint f x n)

theorem homotopyGroupMap_apply {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) (a : homotopyGroup x n) :
    homotopyGroupMap f x n a = mapπ₀ (iteratedLoopMap f x (n + 1)) a := by
  unfold homotopyGroupMap
  rw [iteratedLoopMap_succ]
  rfl

private theorem loopMap_hasInverse {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (h : categoricalEquivalences f) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (hf : f.app _ x = y) : HasSimplicialHomotopyInverse (loopMap f hf) := by
  subst y
  exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap f h x x

/-- A categorical equivalence of Kan complexes induces a simplicial homotopy
equivalence at every strict loop stage. -/
theorem hasSimplicialHomotopyInverse_iteratedLoopMap {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (hf : categoricalEquivalences f)
    (x : X _⦋0⦌) (n : ℕ) : HasSimplicialHomotopyInverse (iteratedLoopMap f x n) := by
  induction n with
  | zero =>
    rw [iteratedLoopMap_zero]
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1 hf
  | succ n ih =>
    let := iteratedLoop_kan x n
    let := iteratedLoop_kan (f.app _ x) n
    let g := iteratedLoopMap f x n
    have hg := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan g).2 ih
    rw [iteratedLoopMap_succ]
    exact loopMap_hasInverse g hg (iteratedLoopMap_basepoint f x n)

/-- Cisinski Corollary 3.8.5. The induced map in every positive degree
`n + 1` is a multiplicative equivalence. -/
def homotopyGroupIso {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (hf : categoricalEquivalences f) (x : X _⦋0⦌) (n : ℕ) :
    homotopyGroup x n ≃* homotopyGroup (f.app _ x) n :=
  MulEquiv.ofBijective (homotopyGroupMap f x n) <| by
    have h :
        (fun a : homotopyGroup x n ↦ homotopyGroupMap f x n a) =
          mapπ₀ (iteratedLoopMap f x (n + 1)) :=
      funext (homotopyGroupMap_apply f x n)
    change Function.Bijective (fun a : homotopyGroup x n ↦ homotopyGroupMap f x n a)
    rw [h]
    exact SimplicialCategoryGenerators.bijective_mapπ₀
      (hasSimplicialHomotopyInverse_iteratedLoopMap f hf x (n + 1))

/-- The equivalence computes the map of components of the actual iterated
fixed-endpoint cylinder map. -/
theorem homotopyGroupIso_apply {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (hf : categoricalEquivalences f) (x : X _⦋0⦌) (n : ℕ)
    (a : homotopyGroup x n) :
    homotopyGroupIso f hf x n a = mapπ₀ (iteratedLoopMap f x (n + 1)) a := by
  unfold homotopyGroupIso
  exact homotopyGroupMap_apply f x n a

end

end LeanFormalizations.Quasicategories.SimplicialLoopSpaces
