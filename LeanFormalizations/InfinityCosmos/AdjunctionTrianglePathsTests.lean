module

import LeanFormalizations.InfinityCosmos.AdjunctionTrianglePaths
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Paths for the coherent nerve and a disconnected base

Use the actual coherent nerve on the endomorphism quasicategory with the
two prescribed horns. On the walking arrow, realize an actual joint choice.
Use its core separately as a Kan base with no reverse path.

The [nerve edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L186)
are by Joël Riou (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.AdjunctionTrianglePathsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

open JointTetrahedron PrescribedTriangle

theorem nerveComparison {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (x : (extensions (omega f g η ε α)) _⦋0⦌) (y : (extensions (tau f g η ε β)) _⦋0⦌) :
    HasSimplicialHomotopyInverse (postConnecting _ _ x y (E.map Y Y)) ∧
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap
      (postMiddle (E.map Y Y) (rim (doubleWhisker f g η) (counitDiagonal f g ε) ε))
      ((missing (omega f g η ε α)).app _ x) ((missing (tau f g η ε β)).app _ y)) := by
  have h := coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y
  exact ⟨postConnecting_inverse _ _ x y _ h, postPaths_inverse _ _ x y _ h⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (r : RightFiller i i (Identity.unit A) (Identity.counit A))
      (l : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (x : (extensions (omega i i (Identity.unit A) (Identity.counit A) r)) _⦋0⦌)
      (y : (extensions (tau i i (Identity.unit A) (Identity.counit A) l)) _⦋0⦌),
      Nonempty ((JointTetrahedron.paths _ _ x y) _⦋0⦌) ∧
      HasSimplicialHomotopyInverse (postConnecting _ _ x y (E.map A A)) := by
  obtain ⟨r, l, _, _, ⟨a⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨x, y, _, _, ⟨j, _⟩, _⟩ := Identity.triangle_paths A r l
  exact ⟨r, l, x, y, ⟨(JointTetrahedron.trace _ _ x y).app _ (j.app _ a)⟩,
    (nerveComparison i i _ _ r l x y).1⟩

section Empty

open Limits MorphismProperty HomotopicalAlgebra ContractibleLegPaths
open scoped SSet.modelCategoryQuillen

private abbrev N := nerve (Fin 2)
private abbrev M := (equivalenceCore N : SSet.{0})

private def vertex (i : Fin 2) : M _⦋0⦌ :=
  ⟨nerveEquiv.symm i, fun θ ↦ ⟨(Edge.InvStruct.invStructId (nerveEquiv.symm i : N _⦋0⦌)).ofEq (by
    rw [show θ = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    rfl)⟩⟩

private abbrev p := fixedSourceArrowsTarget (vertex 1)
private abbrev q : Δ[0] ⟶ M := SSet.const (vertex 0)

/-- Each domain is contractible, but no reverse arrow exists.
Both ends of the comparison and the common space are empty. -/
theorem emptySpan :
    ∃ (x : (fixedSourceArrows (vertex 1)) _⦋0⦌) (y : (Δ[0] : SSet.{0}) _⦋0⦌),
      IsEmpty ((pullback p q) _⦋0⦌) ∧ IsEmpty ((lifts p q x y) _⦋0⦌) ∧
      IsEmpty ((cylinderMappingFiber (p.app _ x) (q.app _ y)) _⦋0⦌) ∧
      HasSimplicialHomotopyInverse (toJoint p q x y) ∧
      HasSimplicialHomotopyInverse (toPath p q x y) := by
  let : M.KanComplex := kanComplex_equivalenceCore _
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let := pullback_fibration_of_fixedSourceTarget (vertex 1)
  let : (fixedSourceArrows (vertex 1)).KanComplex := isFibrant_of_fibration p
  let a : Δ[0] ⟶ fixedSourceArrows (vertex 1) :=
    (fixedSourceArrowsHomEquiv _).symm ⟨SSet.const (vertex 1), comp_const _ _⟩
  let x := yonedaEquiv a
  let y := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have hx : p.app _ x = vertex 1 := by
    rw [show p.app _ x = yonedaEquiv (a ≫ p) from (yonedaEquiv_comp _ _).symm, p,
      ← fixedSourceArrowsHomEquiv_target]
    dsimp only [a]
    rw [Equiv.apply_symm_apply, comp_const]
    rfl
  have h : IsEmpty ((cylinderMappingFiber (p.app _ x) (q.app _ y)) _⦋0⦌) := by
    rw [hx, show q.app _ y = vertex 0 from rfl]
    constructor
    intro z
    let e := (cylinderMappingFiberVertexEquiv _ _ z).map (equivalenceCore N).ι
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv e))
  let : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  have hj := inverse_toJoint p q x y
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_fixedSourceArrows_terminal _))
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _))
  refine ⟨x, y, ?_, ⟨fun z ↦ h.false ((toPath p q x y).app _ z)⟩, h, hj, inverse_toPath _ _ _ _⟩
  obtain ⟨j, _⟩ := hj
  exact ⟨fun z ↦ h.false ((toPath p q x y).app _ (j.app _ z))⟩

end Empty

end

end LeanFormalizations.AdjunctionTrianglePathsTests
