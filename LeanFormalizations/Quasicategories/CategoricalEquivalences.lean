module

public import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# The categorical-equivalence test

Test a simplicial map by precomposition into each quasicategory in the same
universe and then by isomorphism classes in the resulting homotopy categories.
The inner-anodyne implication is used in the categorical-equivalence comparison
in Cisinski's *Higher Categories and Homotopical Algebra*, Ch. 3.
-/

public section

open CategoryTheory CategoryTheory.MorphismProperty
open scoped Simplicial

universe u

namespace SSet

/-- A map passes the categorical-equivalence test if restriction into each
quasicategory induces a bijection on isomorphism classes in the homotopy category. -/
@[expose]
def categoricalEquivalences : MorphismProperty SSet.{u} :=
  fun _ _ f ↦ ∀ (Q : SSet.{u}) [Quasicategory Q],
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q))

/-- Inner anodyne extensions pass the categorical-equivalence test. -/
theorem innerAnodyneExtensions.categoricalEquivalence {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) : categoricalEquivalences i := by
  intro Q _
  exact bijective_hoIsoClasses_of_rlp_monomorphisms (hi.rlp_pre (Q := Q))

example : categoricalEquivalences (horn.{u} 2 1).ι :=
  (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence

end SSet
