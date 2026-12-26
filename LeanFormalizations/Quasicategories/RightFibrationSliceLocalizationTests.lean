module

import LeanFormalizations.Quasicategories.RightFibrationSliceLocalization
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests
import all LeanFormalizations.Quasicategories.RightFibrationComponentPushforwardTests

open CategoryTheory Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory

noncomputable section

-- The terminal vertex over the edge is outside the right-fibrant subcategory.
private theorem terminal_inverted :
    ¬ rightFibrations ((Over.map terminalPoint).obj pointRF.obj).hom ∧
      IsIso ((sliceComponents B).map face) :=
  ⟨postcomposition_not_right,
    isIso_sliceComponents_map_of_rightAnodyne face rightAnodyneExtensions_terminalEndpoint⟩

-- At the other endpoint even a strict right fibration need not become terminal.
private theorem initial_not_inverted : ¬ IsIso ((sliceComponents B).map inclusionRF.hom) := by
  intro h
  have hi := (NatIso.isIso_map_iff (projectionIsoSliceComponents B) inclusionRF).2 h
  have hw := (pointwiseEquivalences_iff_isIso_projection_map inclusionRF).2 hi
  let v := terminalPoint ≫ 𝟙 B
  obtain ⟨r, _⟩ := hw v
  exact noPointAtTerminal (pullback.lift v (𝟙 P) (by simp) ≫ r)

-- The interval collapse over a point is inverted but cannot be right anodyne.
private theorem collapse_inverted :
    ∃ (X Y : Over P) (f : X ⟶ Y), IsIso ((sliceComponents P).map f) ∧
      ¬ rightAnodyneExtensions f.left := by
  let p : B ⟶ P := stdSimplex.isTerminalObj₀.from B
  let r : Over.mk p ⟶ Over.mk (𝟙 P) := Over.homMk p (Category.comp_id _)
  let i : Over.mk (𝟙 P) ⟶ Over.mk p :=
    Over.homMk terminalPoint (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have e : i ≫ r = 𝟙 _ := Over.OverMorphism.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso ((sliceComponents P).map i) :=
    isIso_sliceComponents_map_of_rightAnodyne i rightAnodyneExtensions_terminalEndpoint
  refine ⟨_, _, r, IsIso.of_isIso_fac_left
    (show (sliceComponents P).map i ≫ (sliceComponents P).map r = 𝟙 _ by
      rw [← Functor.map_comp, e, (sliceComponents P).map_id]), ?_⟩
  intro hr
  have : Mono p := ((anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map p).1
    (rightAnodyneExtensions_le_anodyneExtensions _ hr)).1
  exact cofaces_unequal ((cancel_mono p).1 (stdSimplex.isTerminalObj₀.hom_ext _ _))

end

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
