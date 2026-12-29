module

public import LeanFormalizations.Quasicategories.KanQuillenSliceModel
public import LeanFormalizations.Quasicategories.SimplicialHomotopyGroupInvariance
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-!
# Homotopy groups via the actual Ex∞ unit

Cisinski §3.8.6. The canonical unit is a trivial cofibration in the
Kan–Quillen model and gives a bijection on vertices. Take the original iterated
loop group in Ex∞ at the literal image of the specified vertex. For Kan inputs,
the actual unit induces a multiplicative equivalence in every positive degree.
-/

public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

universe u

noncomputable section

/-- The canonical Ex∞ unit is a trivial cofibration in the named Kan–Quillen model. -/
theorem trivialCofibration_exInfinityUnit (X : SSet.{u}) :
    @trivialCofibrations SSet.{u} _ KanQuillen.model.categoryWithCofibrations
      KanQuillen.model.categoryWithWeakEquivalences _ _ (exInfinityUnit.app X) :=
  KanQuillen.model_spec.2.2.1.symm ▸ anodyneExtensions_exInfinityUnit X

/-- The literal degree-zero component of the Ex∞ unit is a bijection. -/
def exInfinityVertexEquiv (X : SSet.{u}) : X _⦋0⦌ ≃ (exInfinity.obj X) _⦋0⦌ :=
  Equiv.ofBijective _ ((isIso_iff_bijective _).1 (isIso_exInfinityUnit_app_zero X))

theorem exInfinityVertexEquiv_apply (X : SSet.{u}) (x : X _⦋0⦌) :
    exInfinityVertexEquiv X x = (exInfinityUnit.app X).app (op ⦋0⦌) x := by
  unfold exInfinityVertexEquiv
  rfl

/-- The actual vertex bijection commutes with the actual Ex∞ map. -/
theorem exInfinityVertexEquiv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    exInfinityVertexEquiv Y (f.app _ x) = (exInfinity.map f).app _ (exInfinityVertexEquiv X x) := by
  rw [exInfinityVertexEquiv_apply, exInfinityVertexEquiv_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (exInfinityUnit.naturality f) (op ⦋0⦌)) x

private theorem categoricalEquivalences_of_kanInverted {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) (h : IsIso (toKanHomotopyCategory.map f)) :
    categoricalEquivalences f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).2
    ((isIso_toKanHomotopyCategory_map_iff_of_kan f).1 h)

/-- Ex∞ sends the weak homotopy equivalences of the Kan–Quillen model to
equivalences of ∞-groupoids. -/
theorem categoricalEquivalences_exInfinity_map_of_weakHomotopyEquivalences
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : KanQuillen.weakHomotopyEquivalences f) :
    categoricalEquivalences (exInfinity.map f) := by
  let := kanComplex_exInfinity X
  let := kanComplex_exInfinity Y
  exact categoricalEquivalences_of_kanInverted _
    ((isIso_toKanHomotopyCategory_map_exInfinity_map_iff f).2 hf)

namespace SimplicialLoopSpaces

/-- The group in degree `n + 1` for an arbitrary simplicial set uses the strict
iterated loop group of its Ex∞ at the image of the given vertex. -/
@[expose]
def exInfinityHomotopyGroup {X : SSet.{u}} (x : X _⦋0⦌) (n : ℕ) :=
  homotopyGroup ((exInfinityUnit.app X).app (op ⦋0⦌) x) n

instance {X : SSet.{u}} (x : X _⦋0⦌) (n : ℕ) : Group (exInfinityHomotopyGroup x n) := by
  letI := kanComplex_exInfinity X
  exact inferInstanceAs (Group (homotopyGroup ((exInfinityUnit.app X).app (op ⦋0⦌) x) n))

private theorem categoricalEquivalences_exInfinityUnit (X : SSet.{u}) [X.KanComplex] :
    categoricalEquivalences (exInfinityUnit.app X) := by
  let := kanComplex_exInfinity X
  let i : X ⟶ exInfinity.obj X := exInfinityUnit.app X
  exact categoricalEquivalences_of_kanInverted i (isIso_toKanHomotopyCategory_map_exInfinityUnit X)

/-- For Kan inputs, the original group and the extended one are identified
by the group map induced by the actual unit. -/
def homotopyGroupExInfinityIso {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) (n : ℕ) :
    homotopyGroup x n ≃* exInfinityHomotopyGroup x n := by
  letI := kanComplex_exInfinity X
  let i : X ⟶ exInfinity.obj X := exInfinityUnit.app X
  exact homotopyGroupIso i (categoricalEquivalences_exInfinityUnit X) x n

/-- The comparison computes the component map of the actual iterated based unit. -/
theorem homotopyGroupExInfinityIso_apply {X : SSet.{u}} [X.KanComplex]
    (x : X _⦋0⦌) (n : ℕ) (a : homotopyGroup x n) :
    homotopyGroupExInfinityIso x n a =
      mapπ₀ (iteratedLoopMap (exInfinityUnit.app X : X ⟶ exInfinity.obj X) x (n + 1)) a := by
  let := kanComplex_exInfinity X
  unfold homotopyGroupExInfinityIso
  let i : X ⟶ exInfinity.obj X := exInfinityUnit.app X
  exact homotopyGroupIso_apply i (categoricalEquivalences_exInfinityUnit X) x n a

end SimplicialLoopSpaces

end

end LeanFormalizations.Quasicategories
