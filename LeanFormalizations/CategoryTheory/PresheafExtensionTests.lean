module

import LeanFormalizations.CategoryTheory.PresheafAdjunction
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace LeanFormalizations.CisinskiPresheafExtension

private abbrev U1 : (Fin 2) ⥤ Type := coyoneda.obj (op (1 : Fin 2))
example : (restriction U1).IsRightAdjoint := hasLeftAdjoint U1

-- Actual nonidentity arrow 0→1 and the original natural comparison.
example :
    U1.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) ≫
        (representableIso U1).hom.app (1 : Fin 2) =
      (representableIso U1).hom.app (0 : Fin 2) ≫
        (extension U1).map (yoneda.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) :=
  (representableIso U1).hom.naturality _

example :
    (adjunction U1).homEquiv (yoneda.obj (1 : Fin 2)) Bool
       ((representableIso U1).inv.app (1 : Fin 2) ≫ TypeCat.ofHom (fun _ => false)) ≠
    (adjunction U1).homEquiv (yoneda.obj (1 : Fin 2)) Bool
       ((representableIso U1).inv.app (1 : Fin 2) ≫ TypeCat.ofHom (fun _ => true)) := by
  intro h
  have hc := ((adjunction U1).homEquiv (yoneda.obj (1 : Fin 2)) Bool).injective h
  have he := (cancel_epi ((representableIso U1).inv.app (1 : Fin 2))).1 hc
  have hh := congrArg (fun f : U1.obj (1 : Fin 2) ⟶ Bool => f (𝟙 (1 : Fin 2))) he
  exact Bool.false_ne_true hh

end LeanFormalizations.CisinskiPresheafExtension
