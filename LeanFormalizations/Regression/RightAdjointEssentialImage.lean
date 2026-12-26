module

import LeanFormalizations.CategoryTheory.RightAdjointEssentialImage
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! Ordinary-import regression: the exact original generalized-element
criterion and the same actual positive and negative finite-category unit
components from the standalone source audit. -/

open CategoryTheory Bicategory

noncomputable section

universe u v w

namespace LeanFormalizations.RightAdjointEssentialImage

section GenericClient

variable {D : Type u} [Bicategory.{w,v} D]
  {a b z : D} {f : a ⟶ b} {g : b ⟶ a}

example (adj : Bicategory.Adjunction f g)
    [IsIso adj.counit] (y : z ⟶ a) :
    (Bicategory.postcomp z g).essImage y ↔ IsIso (unitAt adj y) :=
  essImage_iff_isIso_unitAt adj y

example (adj : Bicategory.Adjunction f g) (y : z ⟶ a) :
    (ρ_ y).hom ≫ unitAt adj y ≫ (α_ y f g).hom = y ◁ adj.unit :=
  unitAt_readback adj y

end GenericClient

/-! Real positive and negative generalized elements in Cat: the actual
adjunction collapsing the walking arrow to the point and its right adjoint
selecting the final object. Concrete natural transformations are constructed
on the underlying finite categories before bundling, and finite uniqueness
is explicitly typed, not inferred through opaque Cat carrier projections. -/

namespace Moving

private theorem finiteHomUnique {n : ℕ} {x y : Fin n}
    (m k : x ⟶ y) : m = k := Subsingleton.elim _ _

private abbrev collapse : Fin 2 ⥤ Fin 1 :=
  (Functor.const (Fin 2)).obj 0

private abbrev topChoice : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj (Fin.last 1)

private abbrev bottomChoice : Fin 1 ⥤ Fin 2 :=
  (Functor.const (Fin 1)).obj 0

private def finiteUnit : 𝟭 (Fin 2) ⟶ collapse ⋙ topChoice where
  app x := homOfLE (Fin.le_last x)
  naturality := by intro _ _ _; exact Subsingleton.elim _ _

private def finiteCounitIso : topChoice ⋙ collapse ≅ 𝟭 (Fin 1) :=
  NatIso.ofComponents (fun x => eqToIso (Fin.eq_zero x).symm)
    (by intro _ _ _; exact Subsingleton.elim _ _)

private def finiteAdj :
    Bicategory.Adjunction collapse.toCatHom topChoice.toCatHom where
  unit := Cat.Hom₂.ofNatTrans finiteUnit
  counit := (Cat.Hom.isoMk finiteCounitIso).hom
  left_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 1 _ _ _ _))
  right_triangle :=
    Cat.Hom₂.ext (NatTrans.ext (funext fun _ => @finiteHomUnique 2 _ _ _ _))

private instance finiteAdjCounitIsIso : IsIso finiteAdj.counit := by
  change IsIso (Cat.Hom.isoMk finiteCounitIso).hom
  infer_instance

private theorem topInImage :
    (Bicategory.postcomp (Cat.of (Fin 1)) topChoice.toCatHom).essImage
      topChoice.toCatHom :=
  ⟨𝟙 _, ⟨λ_ topChoice.toCatHom⟩⟩

private theorem bottomNotInImage :
    ¬ (Bicategory.postcomp (Cat.of (Fin 1)) topChoice.toCatHom).essImage
      bottomChoice.toCatHom := by
  rintro ⟨x, ⟨e⟩⟩
  have h : Fin.last 1 ≤ (0 : Fin 2) :=
    @leOfHom (Fin 2) _ (Fin.last 1) 0 (e.hom.toNatTrans.app (0 : Fin 1))
  exact (by decide : ¬ Fin.last 1 ≤ (0 : Fin 2)) h

private theorem topUnitInvertible : IsIso (unitAt finiteAdj topChoice.toCatHom) :=
  (essImage_iff_isIso_unitAt finiteAdj topChoice.toCatHom).mp topInImage

private theorem bottomUnitNoninvertible : ¬ IsIso (unitAt finiteAdj bottomChoice.toCatHom) :=
  fun h => bottomNotInImage
    ((essImage_iff_isIso_unitAt finiteAdj bottomChoice.toCatHom).mpr h)

end Moving

end LeanFormalizations.RightAdjointEssentialImage

#print axioms LeanFormalizations.RightAdjointEssentialImage.Moving.topInImage
#print axioms LeanFormalizations.RightAdjointEssentialImage.Moving.bottomNotInImage
#print axioms LeanFormalizations.RightAdjointEssentialImage.Moving.topUnitInvertible
#print axioms LeanFormalizations.RightAdjointEssentialImage.Moving.bottomUnitNoninvertible

end
