module

public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory

/-!
# The localization unit of ordinary groupoidification

The free-groupoid adjunction uses the localization of a small category at all of
its morphisms as its unit.
-/

public section

open CategoryTheory

universe u

namespace LeanFormalizations

/-- The unit of the ordinary free-groupoid adjunction exhibits the groupoid
as the localization of the source at all morphisms. -/
theorem groupoidificationUnit_isLocalization (C : Type u) [SmallCategory C] :
    ((Grpd.freeForgetAdjunction.unit.app (Cat.of C)).toFunctor).IsLocalization
      (⊤ : MorphismProperty C) := by
  rw [Grpd.freeForgetAdjunction_unit_app]
  exact (inferInstance : (FreeGroupoid.of C).IsLocalization (⊤ : MorphismProperty C))

end LeanFormalizations
