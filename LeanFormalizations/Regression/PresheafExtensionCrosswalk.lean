module

import LeanFormalizations

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace LeanFormalizations
universe u v
variable {A : Type u} [SmallCategory A] {C : Type v} [Category.{u} C]

-- The verified .12 literal restriction is the transparent .10
-- restriction at U = ordinary yoneda ⋙ F. No transport or new theorem.
example (F : (Aᵒᵖ ⥤ Type u) ⥤ C) :
    CisinskiPresheafAdjunction.restrictedYoneda F =
      CisinskiPresheafExtension.restriction (yoneda ⋙ F) := rfl

variable [HasColimitsOfSize.{u,u} C]

-- The .11 normalized comparison is relative to exactly the .10
-- representable iso, not some unrelated unit or abstract equivalence.
example (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) [PreservesColimitsOfSize.{u,u} F] (a : A) :
    (CisinskiPresheafExtension.representableIso U).hom.app a ≫
      (CisinskiPresheafExtensionUniqueness.comparisonIso U F e).hom.app (yoneda.obj a) =
      e.hom.app a := by
  change (((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
      ((uliftYoneda.{u} (C := A)).leftKanExtension U).map
        ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a)) ≫ _ = _
  rw [Category.assoc]
  exact CisinskiPresheafExtensionUniqueness.comparisonIso_normalized U F e a

end LeanFormalizations
