module

import LeanFormalizations.CategoryTheory.PresheafAdjunction
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace LeanFormalizations.CisinskiPresheafExtensionUniqueness

private abbrev F1 : ((Fin 2)ᵒᵖ ⥤ Type) ⥤ Type :=
  (evaluation _ _).obj (op (1 : Fin 2))

example : (uliftYoneda.{0} (C := Fin 2)).leftKanExtension (yoneda ⋙ F1) ≅ F1 :=
  canonicalExtensionIso F1

-- Original moving Yoneda arrow, not a comparison only on abstract objects.
example :
    ((uliftYoneda.{0} (C := Fin 2)).leftKanExtension (yoneda ⋙ F1)).map
        (yoneda.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ≫
      (canonicalExtensionIso F1).hom.app (yoneda.obj (1 : Fin 2)) =
    (canonicalExtensionIso F1).hom.app (yoneda.obj (0 : Fin 2)) ≫
      F1.map (yoneda.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) :=
  (canonicalExtensionIso F1).hom.naturality _

example :
    (uliftYoneda.{0} (C := Fin 2)).leftKanExtension (yoneda (C := Fin 2)) ≅
      𝟭 ((Fin 2)ᵒᵖ ⥤ Type) :=
  yonedaExtensionIdentity (Fin 2)

-- The exact printed normalization on the actual representable at vertex 1.
example :
    ((uliftYoneda.{0} (C := Fin 2)).leftKanExtensionUnit (yoneda ⋙ F1)).app (1 : Fin 2) ≫
      ((uliftYoneda.{0} (C := Fin 2)).leftKanExtension (yoneda ⋙ F1)).map
        ((uliftYonedaIsoYoneda.{0} (C := Fin 2)).hom.app (1 : Fin 2)) ≫
      (canonicalExtensionIso F1).hom.app (yoneda.obj (1 : Fin 2)) =
        𝟙 (F1.obj (yoneda.obj (1 : Fin 2))) :=
  canonicalExtensionIso_normalized F1 (1 : Fin 2)

-- Uniqueness against any normalized isomorphism of these actual functors.
example (δ : (uliftYoneda.{0} (C := Fin 2)).leftKanExtension (yoneda ⋙ F1) ≅ F1)
    (hδ : ∀ a : Fin 2,
      ((uliftYoneda.{0} (C := Fin 2)).leftKanExtensionUnit (yoneda ⋙ F1)).app a ≫
        ((uliftYoneda.{0} (C := Fin 2)).leftKanExtension (yoneda ⋙ F1)).map
          ((uliftYonedaIsoYoneda.{0} (C := Fin 2)).hom.app a) ≫ δ.hom.app (yoneda.obj a) =
        𝟙 (F1.obj (yoneda.obj a))) :
    δ = canonicalExtensionIso F1 :=
  normalized_iso_unique (yoneda ⋙ F1) F1 (Iso.refl _) δ hδ

end LeanFormalizations.CisinskiPresheafExtensionUniqueness
