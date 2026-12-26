module

import LeanFormalizations.Quasicategories.ContravariantSliceExistence
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import all LeanFormalizations.Quasicategories.RightFibrationSliceLocalizationTests
import all LeanFormalizations.Quasicategories.RightFibrationComponentPushforwardTests

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory RightFibrationCategory.Contravariant

-- The arbitrary-base factorization applies even with non-right-fibrant target.
private theorem factorToNonfibrant :
    let Q := (Over.map terminalPoint).obj pointRF.obj
    ¬ rightFibrations Q.hom ∧ Nonempty
      (MapFactorizationData (trivialCofs B) (trivialCofs B).rlp (initial.to Q)) := by
  have := factors B
  exact ⟨postcomposition_not_right, ⟨factorizationData _ _ _⟩⟩

-- The boundary square keeps its original map over the walking arrow.
private theorem actualBoundarySquare :
    let i := boundaryOver (𝟙 B)
    let p := 𝟙 (Over.mk (𝟙 B))
    let a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk p :=
      CategoryTheory.Arrow.homMk i (𝟙 _) rfl
    ∃ (w : Arrow (Over B)) (_ : equivalences B w.hom)
      (s : CategoryTheory.Arrow.mk i ⟶ w) (t : w ⟶ CategoryTheory.Arrow.mk p), s ≫ t = a := by
  dsimp only
  obtain ⟨α, w, hw, h⟩ := boundarySolutionSet B
  have hW : equivalences B (𝟙 (Over.mk (𝟙 B))) := (equivalences B).id_mem _
  obtain ⟨i, s, t, he⟩ := h (𝟙 B) _ hW (CategoryTheory.Arrow.homMk (boundaryOver (𝟙 B)) (𝟙 _) rfl)
  exact ⟨w i, hw i, s, t, he⟩

-- The constructed weak equivalences distinguish the two endpoints.
private theorem endpoints :
    letI := sliceModel B
    WeakEquivalence face ∧ ¬ WeakEquivalence inclusionRF.hom := by
  let := sliceModel B
  exact ⟨((sliceModel_spec B).weakEquivalence_iff_isIso face).2 terminal_inverted.2,
    fun hw ↦ initial_not_inverted ((sliceModel_spec B).weakEquivalence_iff_isIso inclusionRF.hom |>.1 hw)⟩

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
