module

import LeanFormalizations.Quasicategories.RightFibrationDerivedSquare
import all LeanFormalizations.Quasicategories.RightFibrationProperBaseChangeTests
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests

open CategoryTheory Limits SSet

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory SimplicialComponents
noncomputable section

universe u

-- The defining transpose in (4.4.8.5), even for a non-Cartesian square.
private theorem descended_transpose {A' A B' B : SSet.{u}} {q : A' ⟶ B'} {a : A' ⟶ A}
    {p : A ⟶ B} {b : B' ⟶ B} (w : a ≫ p = q ≫ b) (F : RightFibrationCategory A) :
    (pushforwardComponentsAdjunction q).homEquiv
        ((projection _).obj ((pullbackOrdinary a).obj F))
        ((projection _).obj ((pullbackOrdinary b).obj (pushforwardObject p F)))
        ((derivedComponentBaseChange w).app ((projection _).obj F)) =
      (componentFunctor (pullbackFunctor a)).map
          ((pushforwardComponentsAdjunction p).unit.app ((projection _).obj F)) ≫
        (restrictionComponentsSquare w).hom.app ((projection _).obj (pushforwardObject p F)) := by
  rw [derivedComponentBaseChange_eq]
  erw [Adjunction.homEquiv_unit]
  exact (unit_mateEquiv_symm (pushforwardComponentsAdjunction p)
    (pushforwardComponentsAdjunction q) (restrictionComponentsSquare w).hom
    ((projection _).obj F)).symm

-- The actual descended mate fails even when the postcomposition leg is HTT-smooth.
private theorem descended_endpoint :
    smoothMaps terminalPoint ∧
      ¬ IsIso (derivedComponentBaseChange
        (IsPullback.of_hasPullback terminalPoint initialPoint).w) := by
  rw [derivedComponentBaseChange_eq]
  exact endpoint_mate_not_invertible

-- Same restricting vertex, with a proper projection as postcomposition leg.
private theorem descended_projection :
    IsIso (derivedComponentBaseChange (IsPullback.of_hasPullback squareMap initialPoint).w) := by
  rw [derivedComponentBaseChange_eq]
  exact square_mate_invertible

end
end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
