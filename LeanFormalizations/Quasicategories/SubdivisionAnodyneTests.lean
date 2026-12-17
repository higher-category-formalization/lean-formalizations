module

import LeanFormalizations.Quasicategories.SubdivisionAnodyne
import LeanFormalizations.Quasicategories.KanReplacement

open CategoryTheory Limits HomotopicalAlgebra SSet Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

private abbrev interval := (Δ[1] : SSet.{1})
private abbrev fiber := kanReplacement.obj interval
private abbrev projection : fiber ⨯ interval ⟶ interval := prod.snd

-- The base is the walking arrow, so the relative lifting argument is needed.
example {a : (Λ[2, 0] : SSet.{1}) ⟶ SSet.ex.obj (fiber ⨯ interval)}
    {b : Δ[2] ⟶ SSet.ex.obj interval}
    (sq : CommSq a Λ[2, 0].ι (SSet.ex.map projection) b) :
    ∃ l : Δ[2] ⟶ SSet.ex.obj (fiber ⨯ interval),
      Λ[2, 0].ι ≫ l = a ∧ l ≫ SSet.ex.map projection = b := by
  let : fiber.KanComplex := kanComplex_kanReplacement interval
  have hFiber : Fibration (terminal.from fiber) := inferInstance
  let : Fibration projection := (SSet.modelCategoryQuillen.fibration_iff _).2
    ((SSet.modelCategoryQuillen.J.rlp).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (limit.isLimit (pair fiber interval)) terminalIsTerminal)
      ((SSet.modelCategoryQuillen.fibration_iff _).1 hFiber))
  have hp : Fibration (SSet.ex.map projection) := fibration_ex_map projection
  have : HasLiftingProperty Λ[2, (0 : Fin 3)].ι (SSet.ex.map projection) :=
    SSet.anodyneExtensions.horn_ι 0 _ ((HomotopicalAlgebra.fibration_iff _).1 hp)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

-- The full subset occurs at the actual cone apex for the subdivided triangle.
example :
    simplicialJoinInr (SSet.sd.obj (boundary 2 : SSet.{1})) Δ[0] ≫
      (subdivisionBoundaryRightConeIso 2).hom ≫ (stdSimplex.sdIso.app ⦋2⦌).hom =
      SSet.const (ComposableArrows.mk₀ (subdivisionFullSet 2)) := by
  rw [← Category.assoc, subdivisionBoundaryRightConeIso_inr, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
