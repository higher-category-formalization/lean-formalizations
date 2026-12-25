module

import LeanFormalizations
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace LeanFormalizations.CisinskiPresheafAdjunction

private abbrev F1 : ((Fin 2)ᵒᵖ ⥤ Type) ⥤ Type :=
  (evaluation _ _).obj (op (1 : Fin 2))
private abbrev P1 : (Fin 2)ᵒᵖ ⥤ Type := yoneda.obj (1 : Fin 2)

-- The actual edge 0→1 in Fin 2 acts by precomposition with F1's
-- image of the Yoneda edge, not by an arbitrary equivalence.
example (Y : Type) (g : F1.obj (yoneda.obj (1 : Fin 2)) ⟶ Y) :
    ((restrictedYoneda F1).obj Y).map
        (homOfLE (by decide : (0 : Fin 2) ≤ 1)).op g =
      F1.map (yoneda.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) ≫ g := rfl

example : F1.IsLeftAdjoint := hasRightAdjoint F1

example :
  (originalAdjunction F1).homEquiv P1 Bool
      (TypeCat.ofHom (fun _ => false)) ≠
    (originalAdjunction F1).homEquiv P1 Bool
      (TypeCat.ofHom (fun _ => true)) := by
  intro h
  have he := ((originalAdjunction F1).homEquiv P1 Bool).injective h
  have hh := congrArg (fun f : F1.obj P1 ⟶ Bool => f (𝟙 (1 : Fin 2))) he
  exact Bool.false_ne_true hh

end LeanFormalizations.CisinskiPresheafAdjunction
