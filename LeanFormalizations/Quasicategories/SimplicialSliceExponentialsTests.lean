module

import LeanFormalizations.Quasicategories.SimplicialSliceExponentials
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! Pull a transpose back along the nonconstant degeneracy from the triangle to
the interval. Evaluation distinguishes the two interval coordinates while
retaining the outer edge of the triangle as the base coordinate. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory simplicialSliceMonoidalClosed

private abbrev I : SSet.{1} := Δ[1]
private abbrev triangle : SSet.{1} := Δ[2]

private def baseChange : triangle ⟶ I := SSet.stdSimplex.σ (0 : Fin 2)
private def outer : I ⟶ triangle := SSet.stdSimplex.δ (1 : Fin 3)

private abbrev X : Over I := Over.mk (fst I I)
private abbrev F := Over.pullback baseChange
private abbrev pulled : Over triangle := F.obj X

private def transportedEval (f : X ⊗ X ⟶ X) : pulled ⊗ pulled ⟶ pulled :=
  uncurry (F.map (curry f) ≫ (expComparison F X).app X)

private theorem transportedEval_eq (f : X ⊗ X ⟶ X) :
    transportedEval f = inv (CartesianMonoidalCategory.prodComparison F X X) ≫ F.map f := by
  rw [transportedEval, uncurry_eq, whiskerLeft_comp, Category.assoc, expComparison_ev,
    ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
    ← F.map_comp, ← uncurry_eq, uncurry_curry]

private theorem transportedEval_fst : transportedEval (fst X X) = fst pulled pulled := by
  rw [transportedEval_eq, ← CartesianMonoidalCategory.prodComparison_fst F X X, IsIso.inv_hom_id_assoc]

private theorem transportedEval_snd : transportedEval (snd X X) = snd pulled pulled := by
  rw [transportedEval_eq, ← CartesianMonoidalCategory.prodComparison_snd F X X, IsIso.inv_hom_id_assoc]

private def lifted (v : I ⟶ I) : I ⟶ pulled.left :=
  pullback.lift (lift (outer ≫ baseChange) v) outer (by simp)

private def zero : I ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)

private def pairOfLiftedEdges : I ⟶ (pulled ⊗ pulled).left :=
  pullback.lift (lifted (𝟙 I)) (lifted zero) (by simp [lifted])

example : pairOfLiftedEdges ≫ (transportedEval (fst X X)).left ≫ pulled.hom = outer := by
  rw [transportedEval_fst]
  simp [pairOfLiftedEdges, lifted]

example :
    pairOfLiftedEdges ≫ (transportedEval (fst X X)).left ≫
      pullback.fst X.hom baseChange ≫ snd I I = 𝟙 I := by
  rw [transportedEval_fst]
  simp [pairOfLiftedEdges, lifted]

example :
    pairOfLiftedEdges ≫ (transportedEval (snd X X)).left ≫
      pullback.fst X.hom baseChange ≫ snd I I = zero := by
  rw [transportedEval_snd]
  simp [pairOfLiftedEdges, lifted]

example : IsIso ((expComparison F X).app X) := by
  let : MonoidalClosedFunctor F := simplicialSlicePullback_monoidalClosed baseChange
  infer_instance

end
