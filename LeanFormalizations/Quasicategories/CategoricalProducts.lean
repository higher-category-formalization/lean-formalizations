module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Products of categorical equivalences

For the categorical equivalences of simplicial sets in Lurie's *Higher Topos Theory*,
Theorem 2.2.5.1, the isomorphism-class test is preserved by products: the test into
`Q` for a product with `K` is the original test into the quasicategory `Q^K`.
The quasicategory exponential property is also Riehl–Verity, *Elements of ∞-Category
Theory*, Proposition 1.2.10.
-/

public section

open CategoryTheory CategoryTheory.MorphismProperty
open MonoidalCategory MonoidalClosed BraidedCategory
open scoped Simplicial

universe u

namespace SSet

private theorem pre_ihomCurry {A B : SSet.{u}} (f : A ⟶ B) (K Q : SSet.{u}) :
    (pre (K ◁ f)).app Q ≫ (ihomCurryIso K A Q).hom =
      (ihomCurryIso K B Q).hom ≫ (pre f).app ((ihom K).obj Q) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_natural_left, uncurry_natural_left]
  simp only [ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc]
  rw [← uncurry_eq ((pre (K ◁ f)).app Q), uncurry_pre,
    associator_inv_naturality_middle_assoc]

/-- Product on the left by any simplicial set preserves categorical equivalences. -/
theorem categoricalEquivalences.whiskerLeft {A B : SSet.{u}} {f : A ⟶ B}
    (hf : categoricalEquivalences f) (K : SSet.{u}) :
    categoricalEquivalences (K ◁ f) := by
  intro Q _
  let test := hoFunctor ⋙ isomorphismClasses
  have : IsIso (test.map ((pre f).app ((ihom K).obj Q))) :=
    (CategoryTheory.isIso_iff_bijective _).2 (hf ((ihom K).obj Q))
  have h := congrArg test.map (pre_ihomCurry f K Q)
  simp only [Functor.map_comp] at h
  have : IsIso (test.map ((pre (K ◁ f)).app Q) ≫ test.map (ihomCurryIso K A Q).hom) := by
    rw [h]
    infer_instance
  exact (CategoryTheory.isIso_iff_bijective _).1
    (IsIso.of_isIso_comp_right _ (test.map (ihomCurryIso K A Q).hom))

/-- Product on the right by any simplicial set preserves categorical equivalences. -/
theorem categoricalEquivalences.whiskerRight {A B : SSet.{u}} {f : A ⟶ B}
    (hf : categoricalEquivalences f) (K : SSet.{u}) :
    categoricalEquivalences (f ▷ K) := by
  have h₁ : categoricalEquivalences (β_ K A).hom := categoricalEquivalences.of_isIso _
  have h₂ : categoricalEquivalences (β_ K B).hom := categoricalEquivalences.of_isIso _
  have h₃ : categoricalEquivalences ((K ◁ f) ≫ (β_ K B).hom) :=
    categoricalEquivalences.comp_mem _ _ (hf.whiskerLeft K) h₂
  rw [braiding_naturality_right] at h₃
  exact categoricalEquivalences.of_precomp _ _ h₁ h₃

/-- The product of two categorical equivalences is a categorical equivalence. -/
theorem categoricalEquivalences.tensorHom {A B C D : SSet.{u}} {f : A ⟶ B} {g : C ⟶ D}
    (hf : categoricalEquivalences f) (hg : categoricalEquivalences g) :
    categoricalEquivalences (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact categoricalEquivalences.comp_mem _ _ (hf.whiskerRight C) (hg.whiskerLeft B)

example : categoricalEquivalences
    (coherentIso.sourceInclusion.{u} ⊗ₘ (horn.{u} 2 1).ι) :=
  coherentIso.categoricalEquivalence_sourceInclusion.tensorHom
    ((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence)

end SSet
