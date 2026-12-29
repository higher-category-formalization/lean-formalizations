module

import RiehlVerity.Quasicategories.ArrowComparisonCounterexample

open CategoryTheory SSet

namespace LeanFormalizations.ArrowComparisonCounterexampleTests

open Quasicategories ArrowComparisonCounterexample ArrowHomotopyComparison

theorem simultaneous :
    IsSmothering (comparison Q) ∧ ¬ Function.Injective (comparison Q).obj ∧
      ¬ (comparison Q).Faithful :=
  ⟨comparison_isSmothering Q, not_injective, not_faithful⟩

theorem different_objects :
    ∃ x y, (comparison Q).obj x = (comparison Q).obj y ∧ x ≠ y := by
  by_contra! h
  exact not_injective (fun {x y} ↦ h x y)

theorem different_maps :
    ∃ x y, ∃ f g : x ⟶ y, (comparison Q).map f = (comparison Q).map g ∧ f ≠ g := by
  by_contra! h
  exact not_faithful ⟨fun {x y f g} ↦ h x y f g⟩

end LeanFormalizations.ArrowComparisonCounterexampleTests
