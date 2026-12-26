module

import LeanFormalizations.CategoryTheory.StrictOrdinaryLocalization
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.Const

open CategoryTheory CategoryTheory.Functor
open CategoryTheory.Localization
open CategoryTheory.Localization.Construction
open CategoryTheory.Localization.Construction.WhiskeringLeftEquivalence

noncomputable section

open LeanFormalizations.StrictOrdinaryLocalization

namespace LeanFormalizations.StrictOrdinaryLocalization.Tests

-- The moving control is the actual nonidentity arrow in the ordered Bool category.
def allW : MorphismProperty Bool := ⊤
def edge : (false : Bool) ⟶ true := homOfLE (by decide)

example : ¬ IsIso edge := by
  intro h
  let := h
  exact (by decide : ¬ (true : Bool) ≤ false) (leOfHom (inv edge))

example : IsIso (allW.Q.map edge) :=
  allW.Q_inverts edge (MorphismProperty.top_apply edge)

example : allW.Q.obj false ≠ allW.Q.obj true := by
  intro h
  exact (by decide : (false : Bool) ≠ true) ((Construction.objEquiv allW).injective h)

-- The strict comparison really restricts a nonconstant diagram along Q.
example :
    ((canonical_strict_comparison allW allW.Localization).functor.obj
      (𝟭 allW.Localization)).obj = allW.Q := by
  change allW.Q ⋙ 𝟭 allW.Localization = allW.Q
  exact Functor.comp_id _

example :
    (canonical_strict_comparison allW allW.Localization).inverse.obj
      ((canonical_strict_comparison allW allW.Localization).functor.obj
        (𝟭 allW.Localization)) = 𝟭 allW.Localization :=
  (Functor.congr_obj (canonical_strict_comparison allW allW.Localization).unit_eq
    (𝟭 allW.Localization)).symm

-- A genuine natural transformation carries the chosen nonidentity arrow.
example :
    ((canonical_strict_comparison allW allW.Localization).functor.map
      ((Functor.const allW.Localization).map (allW.Q.map edge))).hom.app false =
      allW.Q.map edge := rfl

end LeanFormalizations.StrictOrdinaryLocalization.Tests
