module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.GrothendieckDegreewiseInjective
public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.KInjectiveResolutionInterface

public section

open CategoryTheory

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The exact resolution interface consumed by the derived direct-image adjunctions. -/
theorem hasKInjectiveResolutions_of_grothendieckAbelian : HasKInjectiveResolutions C := by
  intro K
  obtain ⟨I, f, _, hq, hI⟩ := exists_mono_quasiIso_isKInjective K
  exact ⟨I, hI, f, hq⟩

#print axioms hasKInjectiveResolutions_of_grothendieckAbelian

end LeanFormalizations.HomologicalAlgebra
