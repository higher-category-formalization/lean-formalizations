module

import LeanFormalizations.Quasicategories.KanInverseChoices
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import LeanFormalizations.Quasicategories.RightAnodyneInterval
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The first contraction and the actual transpose homotopy

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.KanInverseChoicesTests

open Quasicategories KanInverseChoices

noncomputable section

theorem relative {T U : SSet.{0}} (j : T ⟶ U) [Mono j]
    (a : T ⟶ choices RightAnodyneInterval.collapse) :
    ∃ d, j ≫ d = a := by
  obtain ⟨h, k⟩ := RightAnodyneInterval.contractible.{0}
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  have := trivial_projection _ k j (inferInstance : Mono j)
  have sq : CommSq a j (projection RightAnodyneInterval.collapse)
      (stdSimplex.isTerminalObj₀.from U) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨_, sq.fac_left⟩

theorem arbitrary {X Y : SSet.{v}} [X.KanComplex] [Y.KanComplex]
    {φ : X ⟶ Y} (h : HasSimplicialHomotopyInverse φ) (z : Δ[0] ⟶ choices φ) :
    ∃ (ψ : Y ⟶ X) (σ : SSet.Homotopy (φ ≫ ψ) (𝟙 X)),
      HasSimplicialHomotopyInverse ψ ∧
      (families φ Δ[0] z).val =
        (CartesianMonoidalCategory.fst _ _ ≫ ψ, CartesianMonoidalCategory.fst _ _ ≫ curry σ.h) := by
  obtain ⟨ψ, σ, a, b⟩ := to_homotopy φ z
  refine ⟨ψ, σ, inverse_equivalence φ h z ψ a, ?_⟩
  rw [families_val, a, b, ← curry_fst, ← curry_fst, uncurry_curry, uncurry_curry]

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

theorem transposes (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (m : UnitChoice f g η) (n : CounitChoice f g ε) :
    HasSimplicialHomotopyInverse (projection m.map) ∧
    ∃ (D : CounitPasting f g η ε β m n) (z : Δ[0] ⟶ KanInverseChoices.choices m.map),
      z ≫ KanInverseChoices.inverse m.map = functionSpaceDiagramPoint n.map ∧
      z ≫ witness m.map = functionSpaceDiagramPoint (curry D.trace.homotopy.h) := by
  let : KanComplex (K f g) := cylinderMappingFiber_kanComplex _ _
  let : KanComplex (L g) := cylinderMappingFiber_kanComplex _ _
  obtain ⟨D⟩ := counit_pasting f g η ε β m n
  exact ⟨contractible _ (transpose_inverse α β m n).1, D, from_homotopy _ _ D.trace.homotopy⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ m : UnitChoice i i (Identity.unit A), HasSimplicialHomotopyInverse (projection m.map) := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨m, n⟩ := Transpose.choices i i (Identity.unit A) (Identity.counit A)
  exact ⟨m, (transposes α β m n).1⟩

end

end LeanFormalizations.KanInverseChoicesTests
