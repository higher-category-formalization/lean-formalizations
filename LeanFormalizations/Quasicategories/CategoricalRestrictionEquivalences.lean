module

public import LeanFormalizations.Quasicategories.CategoricalInverses
public import LeanFormalizations.Quasicategories.CategoricalProducts

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Categorical equivalences detected by function spaces

Restriction along a categorical equivalence induces a categorical equivalence
of function quasicategories. Conversely, testing these restrictions at the
tensor unit recovers the original test on isomorphism classes.
See [Florian Adler's Joyal equivalence lemma](https://github.com/FlorianAdler/inftyCats/blob/c9fe2f3b11f554c1ea2757be1bf64e3a21526a0e/Sections/inftyCats1-5.tex#L1170-L1177).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace SSet

private theorem pre_ihomCurryFirst {A B : SSet.{u}} (f : A ⟶ B) (K Q : SSet.{u}) :
    (pre (f ▷ K)).app Q ≫ (ihomCurryIso A K Q).hom =
      (ihomCurryIso B K Q).hom ≫ (ihom K).map ((pre f).app Q) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_right, uncurry_natural_left, uncurry_pre_app]
  simp only [ihomCurryIso_hom, uncurry_uncurry_ihomCurry, associator_inv_naturality_right_assoc]
  rw [← uncurry_eq ((pre (f ▷ K)).app Q), uncurry_pre,
    associator_inv_naturality_left_assoc]

/-- A map is a categorical equivalence exactly when restriction into every
quasicategory is a categorical equivalence of the two function quasicategories. -/
theorem categoricalEquivalences_iff_pre {A B : SSet.{u}} (f : A ⟶ B) :
    categoricalEquivalences f ↔ ∀ (Q : SSet.{u}) [Quasicategory Q],
      categoricalEquivalences ((pre f).app Q) := by
  let test := hoFunctor ⋙ isomorphismClasses
  constructor
  · intro hf Q _
    apply (categoricalEquivalences_iff_postcomposition _).2
    intro K
    have : IsIso (test.map ((pre (f ▷ K)).app Q)) :=
      (CategoryTheory.isIso_iff_bijective _).2 ((hf.whiskerRight K) Q)
    have h := congrArg test.map (pre_ihomCurryFirst f K Q)
    simp only [Functor.map_comp] at h
    have : IsIso (test.map (ihomCurryIso B K Q).hom ≫ test.map ((ihom K).map ((pre f).app Q))) := by
      rw [← h]
      infer_instance
    exact (CategoryTheory.isIso_iff_bijective _).1
      (IsIso.of_isIso_comp_left (test.map (ihomCurryIso B K Q).hom) _)
  · intro h Q _
    let p := (pre f).app Q
    let e : 𝟭 SSet.{u} ≅ ihom (𝟙_ SSet.{u}) := unitNatIso
    have : IsIso (test.map ((ihom (𝟙_ SSet.{u})).map p)) :=
      (CategoryTheory.isIso_iff_bijective _).2
        ((categoricalEquivalences_iff_postcomposition _).1 (h Q) (𝟙_ SSet.{u}))
    have hp : IsIso (test.map p) := by
      have he : e.hom.app _ ≫ (ihom (𝟙_ SSet.{u})).map p ≫ e.inv.app _ = p :=
        NatIso.naturality_2 e p
      rw [← he, Functor.map_comp, Functor.map_comp]
      infer_instance
    exact (CategoryTheory.isIso_iff_bijective _).1 hp

example : categoricalEquivalences ((pre (horn.{u} 2 1).ι).app (nerve (ULift.{u} (Fin 2)))) := by
  exact (categoricalEquivalences_iff_pre _).1
    ((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence)
    (nerve (ULift.{u} (Fin 2)))

end SSet
