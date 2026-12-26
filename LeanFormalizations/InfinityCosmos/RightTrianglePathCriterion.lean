module

public import LeanFormalizations.InfinityCosmos.FixedBetaPaths
import all LeanFormalizations.InfinityCosmos.FixedBetaPaths
public import LeanFormalizations.InfinityCosmos.OmegaCommonLifting
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# The right-triangle path test for two prescribed triangles

Implement the finite-stage rule of [A2 lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
with actual triangles of *Elements* Definition 2.1.1. Keep β and allow
α to move. From any resulting extension, run paths towards the prescribed
α. Both endpoint evaluation and projection of the trace lift against all
monomorphisms. The space at the prescribed pair can still be empty.
-/

public section

open CategoryTheory SimplicialCategory SSet HomotopicalAlgebra Limits MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage.FixedBeta

open HomotopyTwoCategory Quasicategories JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)] [Quasicategory (sHom Y Y)]
  (β : LeftFiller f g η ε) (α : RightFiller f g η ε)

local notation "Z" => space f g η ε β
local notation "p" => right f g η ε β
local notation "a" => rightVertexEquiv f g η ε α
local notation "J" => tetrahedra f g η ε α β

theorem kan : (Z).KanComplex := by
  let := kanComplex_rightSpace f g η ε
  let := fibration_right f g η ε β
  exact isFibrant_of_fibration p

include α in
/-- The right witness establishes the triangle law. It is free to vary in this space. -/
theorem contractible : (monomorphisms SSet.{v}).rlp (terminal.from Z) := by
  have h := (monomorphisms SSet.{v}).rlp.of_isPullback (over_left f g η ε β)
    (trivial_leftProjection f g η ε α β)
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  rw [← terminal.hom_ext (stdSimplex.isTerminalObj₀.from Z ≫ e.hom) (terminal.from Z)]
  exact (monomorphisms SSet).rlp.comp_mem _ _ h (rlp_of_isIso _ _)

include α in
theorem exists_start : Nonempty ((Z).obj (Opposite.op ⦋0⦌)) := by
  obtain ⟨s, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms
    (contractible f g η ε β α)
  exact ⟨SSet.yonedaEquiv (terminal.from _ ≫ s)⟩

variable (z : (space f g η ε β).obj (Opposite.op ⦋0⦌))

local notation "e" => endpoint f g η ε β α z
local notation "r" => rightPath f g η ε β α z

/-- A family of joint tetrahedra lifts to paths starting at z, retaining
arbitrary prescribed lifts on a simplicial subfamily. -/
theorem trivial_endpoint : (monomorphisms SSet.{v}).rlp e := by
  let := kan f g η ε β
  let := kanComplex_rightSpace f g η ε
  let := fibration_right f g η ε β
  let := PathsToFiber.kan p a z
  let := pullback_fibration_of_fixedSourceTarget z
  have hf : Fibration (PathsToFiber.eval p a z) :=
    (modelCategoryQuillen.fibration_iff _).2
      (modelCategoryQuillen.J.rlp.of_isPullback (PathsToFiber.square p a z)
        ((modelCategoryQuillen.fibration_iff _).1 inferInstance))
  obtain ⟨i, ⟨h⟩, ⟨k⟩⟩ := PathsToFiber.inverse_eval p a z
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (contractible f g η ε β α))
  exact (monomorphisms SSet).rlp.comp_mem _ _
    (rlp_monomorphisms_of_fibration_of_homotopyInverse _ i h k) (rlp_of_isIso _ (iterated f g η ε β α).inv)

theorem comparison :
    HasSimplicialHomotopyInverse e ∧ HasSimplicialHomotopyInverse r :=
  ⟨hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_endpoint f g η ε β α z),
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_trace f g η ε β α z)⟩

theorem higher (x y : (toPair f g η ε β α z) _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap e x y) ∧
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap r x y) := by
  let := kan f g η ε β
  let := kanComplex_rightSpace f g η ε
  let := fibration_right f g η ε β
  let := PathsToFiber.kan p a z
  let := kan_tetrahedra f g η ε α β
  let := cylinderMappingFiber_kanComplex ((p).app _ z) a
  obtain ⟨h, k⟩ := comparison f g η ε β α z
  constructor
  · exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr h) x y
  · exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr k) x y

/-- No prescribed joint witness is required to perform the path test. -/
theorem criterion :
    Nonempty ((J) _⦋0⦌) ↔ Nonempty ((rightSpace f g η ε).Edge ((p).app _ z) a) := by
  obtain ⟨⟨i, _⟩, ⟨k, _⟩⟩ := comparison f g η ε β α z
  let c := cylinderMappingFiberVertexEquiv ((p).app _ z) a
  exact ⟨fun ⟨x⟩ ↦ ⟨c ((i ≫ r).app _ x)⟩, fun ⟨y⟩ ↦ ⟨(k ≫ e).app _ (c.symm y)⟩⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage.FixedBeta
