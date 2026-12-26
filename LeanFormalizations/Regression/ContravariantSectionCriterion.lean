module

import LeanFormalizations.Quasicategories.ContravariantSectionCriterion
import LeanFormalizations.Quasicategories.CoherentCylinder
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import all LeanFormalizations.Quasicategories.RightFibrationSliceLocalizationTests

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory RightFibrationCategory.Contravariant

private noncomputable abbrev projection :
    (Δ[1] : SSet.{0}) ⊗ coherentIso.{0} ⟶ Δ[1] :=
  fst _ _

private noncomputable def cylinderRF : RightFibrationCategory B :=
  ⟨Over.mk projection, by
    rintro _ _ _ ⟨i, _⟩
    exact coherentIso.rlp_cylinder_fst B _ inferInstance⟩

private noncomputable def projectionToBase : cylinderRF ⟶ targetRF :=
  ⟨Over.homMk projection (Category.comp_id _)⟩

example :
    HasSimplicialHomotopyInverse (sectionSpacePostcompose cylinderRF.obj.hom
      targetRF.obj.hom projectionToBase.hom.left projectionToBase.hom.w (𝟙 B)) := by
  let := sliceModel B
  have hf : WeakEquivalence projectionToBase.hom :=
    ⟨(((sliceModel_spec B).trivialFibration_iff projectionToBase.hom).2
      (coherentIso.rlp_cylinder_fst B)).2⟩
  exact (weakEquivalence_iff_sectionSpaceHomotopyInverse projectionToBase).1 hf (𝟙 B)

example :
    ¬ ∀ ⦃A : SSet.{0}⦄ (g : A ⟶ B),
      KanQuillen.weakHomotopyEquivalences
        (sectionSpacePostcompose sourceRF.obj.hom targetRF.obj.hom
          inclusionRF.hom.left inclusionRF.hom.w g) := by
  let := sliceModel B
  intro h
  apply initial_not_inverted
  exact ((sliceModel_spec B).weakEquivalence_iff_isIso inclusionRF.hom).1
    ((weakEquivalence_iff_sectionSpaceWeakHomotopyEquivalences inclusionRF).2 h)

-- The section test already fails on the terminal vertex of the walking arrow.
example :
    let v : P ⟶ B := stdSimplex.δ (0 : Fin 2) ≫ 𝟙 B
    ¬ KanQuillen.weakHomotopyEquivalences (sectionSpacePostcompose sourceRF.obj.hom
      targetRF.obj.hom inclusionRF.hom.left inclusionRF.hom.w v) := by
  intro v h
  let := kanComplex_sectionSpace_right sourceRF.property v
  let := kanComplex_sectionSpace_right targetRF.property v
  obtain ⟨r, _, _⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 h
  let point : P ⟶ pullback targetRF.obj.hom v :=
    pullback.lift v (𝟙 P) (by simp [targetRF])
  exact noPointAtTerminal
    (point ≫ (pointSectionSpaceIso targetRF.obj.hom v).inv ≫
      r ≫ (pointSectionSpaceIso sourceRF.obj.hom v).hom)

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
