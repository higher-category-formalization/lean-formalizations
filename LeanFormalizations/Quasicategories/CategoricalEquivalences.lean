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

private abbrev categoricalEquivalenceTest (Q : SSet.{u}) : MorphismProperty SSet.{u} :=
  ((isomorphisms (Type u)).inverseImage
    (MonoidalClosed.internalHom ⋙ (evaluation SSet SSet).obj Q ⋙
      hoFunctor ⋙ isomorphismClasses)).unop

private theorem categoricalEquivalenceTest_iff {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.{u}) :
    categoricalEquivalenceTest Q f ↔
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q)) :=
  CategoryTheory.isIso_iff_bijective _

instance : categoricalEquivalences.{u}.IsMultiplicative where
  id_mem A Q _ := (categoricalEquivalenceTest_iff (𝟙 A) Q).1 ((categoricalEquivalenceTest Q).id_mem A)
  comp_mem f g hf hg Q _ :=
    (categoricalEquivalenceTest_iff (f ≫ g) Q).1 <|
      (categoricalEquivalenceTest Q).comp_mem f g
        ((categoricalEquivalenceTest_iff f Q).2 (hf Q))
        ((categoricalEquivalenceTest_iff g Q).2 (hg Q))

instance : categoricalEquivalences.{u}.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg Q _ :=
    (categoricalEquivalenceTest_iff f Q).1 <|
      (categoricalEquivalenceTest Q).of_postcomp f g
        ((categoricalEquivalenceTest_iff g Q).2 (hg Q))
        ((categoricalEquivalenceTest_iff (f ≫ g) Q).2 (hfg Q))
  of_precomp f g hf hfg Q _ :=
    (categoricalEquivalenceTest_iff g Q).1 <|
      (categoricalEquivalenceTest Q).of_precomp f g
        ((categoricalEquivalenceTest_iff f Q).2 (hf Q))
        ((categoricalEquivalenceTest_iff (f ≫ g) Q).2 (hfg Q))

instance : categoricalEquivalences.{u}.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} h hg Q _ :=
    (categoricalEquivalenceTest_iff f Q).1 <|
      (categoricalEquivalenceTest Q).of_retract h ((categoricalEquivalenceTest_iff g Q).2 (hg Q))

/-- Inner anodyne extensions pass the categorical-equivalence test. -/
theorem innerAnodyneExtensions.categoricalEquivalence {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) : categoricalEquivalences i := by
  intro Q _
  exact bijective_hoIsoClasses_of_rlp_monomorphisms (hi.rlp_pre (Q := Q))

example : categoricalEquivalences (horn.{u} 2 1).ι :=
  (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence

end SSet
