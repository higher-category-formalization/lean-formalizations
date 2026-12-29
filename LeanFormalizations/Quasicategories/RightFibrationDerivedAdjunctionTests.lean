module

import LeanFormalizations.Quasicategories.RightFibrationDerivedAdjunction
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests
import all LeanFormalizations.Quasicategories.RightFibrationComponentPushforwardTests
import all LeanFormalizations.Quasicategories.RightFibrationDerivedPullbackTests

open CategoryTheory SSet

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory SimplicialComponents

noncomputable section

-- At the initial endpoint the pullback comparison fails on the terminal
-- vertex, even though its actual inverse mate is a natural isomorphism.
private theorem endpoint_mates :
    ¬ IsIso ((pullbackComparison initialPoint).app (Over.mk terminalPoint)) ∧
      IsIso ((mateEquiv (Over.mapPullbackAdj initialPoint)
        (pushforwardComponentsAdjunction initialPoint)).symm (pullbackComparison initialPoint)) :=
  ⟨terminal_derived_not_invertible.2, isIso_pushforwardComparison initialPoint⟩

private abbrev intervalCollapse : B ⟶ P := stdSimplex.isTerminalObj₀.from B
private abbrev vertexObject := (Over.map terminalPoint).obj pointRF.obj

-- Start outside the right-fibrant subcategory and push along a nonidentity map.
-- Check the composite unit, actual extension, representative and its inverse class.
private theorem vertex_extension :
    ¬ rightFibrations vertexObject.hom ∧
    rightAnodyneExtensions (postcompositionUnit intervalCollapse vertexObject).left ∧
    ∃ c : pushforwardObject intervalCollapse ((rightReplacement B).obj vertexObject) ⟶
        (rightReplacement P).obj ((Over.map intervalCollapse).obj vertexObject),
      postcompositionUnit intervalCollapse vertexObject ≫ c.hom =
        (rightReplacementUnit P).app ((Over.map intervalCollapse).obj vertexObject) ∧
      (pushforwardComparison intervalCollapse).app vertexObject =
        (projection (RightFibrationCategory P)).map c ∧
      IsIso ((projection (RightFibrationCategory P)).map c) := by
  obtain ⟨c, hc⟩ := exists_postcompositionExtension intervalCollapse vertexObject
  have e := pushforwardComparison_app intervalCollapse vertexObject c hc
  refine ⟨postcomposition_not_right, rightAnodyne_postcompositionUnit _ _, c, hc, e, ?_⟩
  have := isIso_pushforwardComparison intervalCollapse
  erw [← e]
  exact (NatTrans.isIso_iff_isIso_app _).1 this vertexObject

end

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
