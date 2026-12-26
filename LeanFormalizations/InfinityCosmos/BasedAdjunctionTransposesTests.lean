module

import LeanFormalizations.InfinityCosmos.BasedAdjunctionTransposes
import LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check the based comparison and double loops on the
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.BasedAdjunctionTransposesTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories PrescribedTriangle

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

section
variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "I" => Edge.id (V Y X g)
variable [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

include β in
theorem parameters {T : SSet.{v}} (a : T ⟶ Δ[0]) :
    ∃ (m : UnitChoice f g η) (n : CounitChoice f g ε)
      (k : Δ[0] ⟶ triangleLifts f g η ε α) (d : triangleLifts f g η ε α ⟶ counitLoops f g ε),
      a ≫ vertex ε ≫ m.map ≫ n.map = a ≫ vertex ε ∧
      a ≫ vertex I ≫ n.map ≫ m.map = a ≫ vertex I ∧
      a ≫ k ≫ readTriangle f g η ε α = a ≫ ContractibleLegPaths.pt (rightVertexEquiv f g η ε α) ∧
      a ≫ k ≫ d = a ≫ vertex (Edge.id (edgePoint ε)) ∧
      HasSimplicialHomotopyInverse d := by
  obtain ⟨m, n, _, _, p, r, _, hn⟩ := based_transposes f g η ε α β
  obtain ⟨k, e, e'⟩ := readLoop_point f g η ε α n.map r
  refine ⟨m, n, k, _, ?_, ?_, ?_, ?_, (loop_span f g η ε α n.map r hn).2.1⟩
  · rw [← Category.assoc (vertex ε), p, r]
  · rw [← Category.assoc (vertex I), r, p]
  · rw [e]
  · rw [e']

end

open CompleteSegalSpaces
attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U W : QCat.{0}) : (sHom U W).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U W

local instance target (U W : CompleteSegalSpace.{0}) : (sHom U W).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U W


variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E
local notation "α'" => imageRight f g η ε α E
local notation "β'" => imageLeft f g η ε β E

include β in
theorem coherentNerve :
    type_of% (double_loops f g η ε α β) ∧
    type_of% (double_loops Ff Fg η' ε' α' β') :=
  ⟨double_loops f g η ε α β, double_loops Ff Fg η' ε' α' β'⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (a : RightFiller i i (Identity.unit A) (Identity.counit A))
      (b : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      type_of% (coherentNerve i i _ _ a b) := by
  obtain ⟨a, b, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨a, b, coherentNerve i i _ _ a b⟩

end

end LeanFormalizations.BasedAdjunctionTransposesTests
