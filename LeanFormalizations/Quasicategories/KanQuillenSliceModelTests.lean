module

import LeanFormalizations.Quasicategories.KanQuillenSliceModel

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.KanQuillenSliceModelTests

open RightFibrationCategory SimplicialComponents

noncomputable section

private abbrev Pt := (Δ[0] : SSet.{0})
private abbrev Edge := (Δ[1] : SSet.{0})
private abbrev first : Pt ⟶ Edge := stdSimplex.δ (1 : Fin 2)
private abbrev last : Pt ⟶ Edge := stdSimplex.δ (0 : Fin 2)
private abbrev collapse : Edge ⟶ Pt := stdSimplex.isTerminalObj₀.from _

private theorem underlying : IsIso (toKanHomotopyCategory.map first) :=
  isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ leftAnodyneExtensions_initialEndpoint)

-- The same first vertex over the point is inverted even though its
-- codomain in the slice is not fibrant. The total map is not right cofinal.
private theorem overPoint :
    IsIso ((sliceComponents Pt).map (finalityTriangle first collapse)) ∧
    ¬ @IsFibrant (Over Pt) _ (KanQuillen.sliceModel Pt).categoryWithFibrations _
      (Over.mk collapse) ∧ ¬ IsRightCofinal first := by
  let : Pt.KanComplex := kanComplex_standardPoint
  have h := (KanQuillen.isIso_sliceComponents_map_iff (finalityTriangle first collapse)).2
    underlying
  refine ⟨h, ?_, not_isRightCofinal_initialEndpoint⟩
  intro hf
  let _ : ModelCategory (Over Pt) := KanQuillen.sliceModel Pt
  have hr : rightFibrations collapse :=
    ((KanQuillen.kanBase Pt).fibrant (Over.mk collapse)).1 hf
  exact not_isRightCofinal_initialEndpoint
    ((isIso_sliceComponents_map_iff_isRightCofinal (finalityTriangle first collapse) hr).1 h)

-- Over the edge itself only the last vertex is inverted. Thus one cannot
-- remove the Kan hypothesis in the total-space test.
private theorem overEdge :
    ¬ Edge.KanComplex ∧
    ¬ IsIso ((sliceComponents Edge).map (finalityTriangle first (𝟙 Edge))) ∧
    IsIso ((sliceComponents Edge).map (finalityTriangle last (𝟙 Edge))) := by
  exact ⟨fun h ↦ not_isRightCofinal_initialEndpoint
    ((KanQuillen.isRightCofinal_iff first).2 underlying),
    fun h ↦ not_isRightCofinal_initialEndpoint
      ((isIso_sliceComponents_map_iff_isRightCofinal (finalityTriangle first (𝟙 Edge))
        (rightFibrations.id_mem _)).1 h),
    (isIso_sliceComponents_map_iff_isRightCofinal (finalityTriangle last (𝟙 Edge))
      (rightFibrations.id_mem _)).2 isRightCofinal_terminalEndpoint⟩

private theorem overGroupoid :
    @IsContravariantModel coherentIso.{0} (KanQuillen.sliceModel _) := by
  let : coherentIso.{0}.KanComplex := (modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from)
  exact KanQuillen.kanBase _

-- Only the two original specifications are supplied.
private theorem candidate (M : ModelCategory (Over Pt))
    (hc : @cofibrations (Over Pt) _ M.categoryWithCofibrations = monomorphisms _)
    (hf : ∀ X, @IsFibrant (Over Pt) _ M.categoryWithFibrations _ X ↔ rightFibrations X.hom) :
    @IsContravariantModel Pt M := by
  let : Pt.KanComplex := kanComplex_standardPoint
  rw [KanQuillen.slice_unique Pt M hc hf]
  exact KanQuillen.kanBase Pt

end

end LeanFormalizations.Quasicategories.KanQuillenSliceModelTests
