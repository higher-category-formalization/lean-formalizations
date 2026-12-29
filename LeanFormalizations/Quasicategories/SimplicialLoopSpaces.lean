module

public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Iterated loop spaces of Kan complexes

Cisinski, *Higher Categories and Homotopical Algebra*, (3.8.1.1)–(3.8.1.3).
The loop space is the cylinder mapping fiber at two copies of the given vertex.
Its iterates retain the distinguished identity edge at each stage. The homotopy
group in positive degree is the component type of the corresponding iterate.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplicialLoopSpaces

noncomputable section

/-- The loop space of a simplicial set at the specified vertex. -/
abbrev loopSpace {X : SSet.{u}} (x : X _⦋0⦌) :=
  cylinderMappingFiber x x

/-- The identity edge is the distinguished vertex of the loop space. -/
def loopBasepoint {X : SSet.{u}} (x : X _⦋0⦌) : (loopSpace x) _⦋0⦌ :=
  (cylinderMappingFiberVertexEquiv x x).symm (Edge.id x)

@[simp]
theorem loopBasepoint_edge {X : SSet.{u}} (x : X _⦋0⦌) :
    cylinderMappingFiberVertexEquiv x x (loopBasepoint x) = Edge.id x :=
  (cylinderMappingFiberVertexEquiv x x).apply_symm_apply _

/-- The loop space of a quasicategory is Kan. -/
theorem loopSpace_kan {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    (loopSpace x).KanComplex :=
  cylinderMappingFiber_kanComplex x x

/-- Iterate the actual loop space at its identity vertex. The zeroth stage retains the
original simplicial set and vertex. -/
@[expose]
def iteratedLoop {X : SSet.{u}} (x : X _⦋0⦌) : ℕ → Σ Y : SSet.{u}, Y _⦋0⦌
  | 0 => ⟨X, x⟩
  | n + 1 => ⟨loopSpace (iteratedLoop x n).2, loopBasepoint (iteratedLoop x n).2⟩

/-- All stages of the iteration on a Kan complex are Kan. -/
theorem iteratedLoop_kan {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) (n : ℕ) :
    (iteratedLoop x n).1.KanComplex := by
  induction n with
  | zero => exact inferInstanceAs X.KanComplex
  | succ n ih =>
    let := ih
    exact loopSpace_kan (iteratedLoop x n).2

/-- The homotopy group in degree `n + 1` is the actual type of components of
the `(n + 1)`st loop space. -/
@[expose]
def homotopyGroup {X : SSet.{u}} (x : X _⦋0⦌) (n : ℕ) :=
  π₀ (iteratedLoop x (n + 1)).1

/-- The component bijection identifies homotopy classes with endomorphisms at the preceding
stage's specified vertex. -/
def homotopyGroupEquiv {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) (n : ℕ) :
    homotopyGroup x n ≃
      (HomotopyCategory.mk (iteratedLoop x n).2 ⟶ HomotopyCategory.mk (iteratedLoop x n).2) := by
  letI := iteratedLoop_kan x n
  exact cylinderMappingFiberComponentsEquiv (iteratedLoop x n).2 (iteratedLoop x n).2

private def endomorphismEquivOppositeAut {C : Type*} [Category* C] [IsGroupoid C] (x : C) :
    (x ⟶ x) ≃ (Aut x)ᵐᵒᵖ where
  toFun f := MulOpposite.op (Aut.of (asIso f))
  invFun f := f.unop.asIso.hom
  left_inv _ := rfl
  right_inv f := by
    apply MulOpposite.unop_injective
    apply Aut.ext
    exact Iso.ext rfl

/-- The same classes as automorphisms, multiplied in chronological order. -/
def homotopyGroupAut {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) (n : ℕ) :
    homotopyGroup x n ≃ (Aut (HomotopyCategory.mk (iteratedLoop x n).2))ᵐᵒᵖ := by
  let Y := (iteratedLoop x n).1
  letI : IsGroupoid Y.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid Y).mp (iteratedLoop_kan x n)).2
  exact (homotopyGroupEquiv x n).trans (endomorphismEquivOppositeAut _)

/-- Composition of loop classes is transferred from the ordinary homotopy category.
The opposite automorphism group orders the inputs as successive edges. -/
instance {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) (n : ℕ) :
    Group (homotopyGroup x n) :=
  (homotopyGroupAut x n).group

/-- Multiplication of loop classes traverses the first class and then the second. -/
theorem homotopyGroupEquiv_mul {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) (n : ℕ)
    (a b : homotopyGroup x n) :
    homotopyGroupEquiv x n (a * b) = homotopyGroupEquiv x n a ≫ homotopyGroupEquiv x n b := by
  let e := homotopyGroupAut x n
  change (e (e.symm (e a * e b))).unop.asIso.hom = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The unit of each homotopy group is the class of the distinguished identity edge. -/
theorem homotopyGroup_one_eq_basepoint {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) (n : ℕ) :
    (1 : homotopyGroup x n) = (π₀.mk (iteratedLoop x (n + 1)).2 : homotopyGroup x n) := by
  apply (homotopyGroupEquiv x n).injective
  let e := homotopyGroupAut x n
  change (e (e.symm 1)).unop.asIso.hom = _
  rw [Equiv.apply_symm_apply]
  let := iteratedLoop_kan x n
  change 𝟙 _ = cylinderMappingFiberComponentsEquiv (iteratedLoop x n).2 (iteratedLoop x n).2
    (π₀.mk (loopBasepoint (iteratedLoop x n).2))
  rw [cylinderMappingFiberComponentsEquiv_mk, loopBasepoint_edge, HomotopyCategory.homMk_id]

end

end LeanFormalizations.Quasicategories.SimplicialLoopSpaces
