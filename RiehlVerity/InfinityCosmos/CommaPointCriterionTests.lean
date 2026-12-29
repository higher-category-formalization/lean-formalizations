module

import RiehlVerity.InfinityCosmos.CommaPointCriterion
import all RiehlVerity.InfinityCosmos.EligibleAdjunctionRepresentativesTests

open CategoryTheory Limits SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaPointCriterionTests

open HomotopyTwoCategory CommaPointCriterion

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {T A : D}
    (K : InfinityCosmos D) (hT : IsTerminal T) (a : T ⟶ A)

/-- Unpack both adjunctions, retaining the same point. -/
theorem both :
    (Nonempty (Bicategory.Adjunction (ofHom a) (ofHom (hT.from A))) ∧
      Nonempty (Bicategory.Adjunction (ofHom (hT.from A)) (ofHom a))) ↔
    (IsRepresentableEquivalence (commaP1 K a (𝟙 A)) ∧
      IsRepresentableEquivalence (commaP0 K (𝟙 A) a)) := by
  exact and_congr ((initial_iff K hT a).trans
      (and_iff_right (CommaRightSection.isofibration_p₁ K a (𝟙 A))))
    ((terminal_iff K hT a).trans (and_iff_right (CommaLeftSection.isofibration_p₀ K a (𝟙 A))))

open EligibleAdjunctionRepresentativesTests

private noncomputable abbrev L := quasicategoryInfinityCosmos.{0}

private noncomputable def pt : IsTerminal point :=
  IsTerminal.ofUniqueHom
    (fun Q ↦ ObjectProperty.homMk (CartesianMonoidalCategory.isTerminalTensorUnit.from Q.obj))
    (fun _ _ ↦ ObjectProperty.hom_ext _ (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))

/-- The arrow 0 → 1 has no reverse, so 0 fails the domain test. -/
theorem zero :
    ¬ IsRepresentableEquivalence (commaP0 L (𝟙 interval) (pick x)) := by
  intro h
  apply noAdjunction
  exact (terminal_iff L pt (pick x)).mpr ⟨CommaLeftSection.isofibration_p₀ L _ _, h⟩

/-- Similarly 1 fails the codomain test. -/
theorem one :
    ¬ IsRepresentableEquivalence (commaP1 L (pick y) (𝟙 interval)) := by
  intro h
  have h₁ := (initial_iff L pt (pick y)).mpr ⟨CommaRightSection.isofibration_p₁ L _ _, h⟩
  obtain ⟨u⟩ := (isInitialElement_iff L pt (pick y)).mp h₁ point (pick x)
  have he : ofHom (pt.from point) ≫ pick y = pick y := by
    rw [EligibleAdjunctionRepresentativesTests.unique (ofHom (pt.from point)),
      Category.id_comp]
  exact noReverse (eqToHom he.symm ≫ u.default)

end LeanFormalizations.InfinityCosmos.CommaPointCriterionTests
