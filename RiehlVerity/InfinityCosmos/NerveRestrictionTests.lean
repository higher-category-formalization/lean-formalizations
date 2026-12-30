module

import RiehlVerity.InfinityCosmos.NerveRestriction
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# A noninvertible adjunction of ordinary shapes

The projection from the walking arrow to a point has the terminal endpoint
as right adjoint. Restriction along that endpoint is therefore left adjoint
to restriction along the projection.
-/

open CategoryTheory SimplicialCategory LeanFormalizations.InfinityCosmos
open NerveRestriction HomotopyTwoCategory DiagramLimits

universe u v

namespace LeanFormalizations.InfinityCosmos.NerveRestrictionTests

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (A : C)

example {P Q : SSet.QCat.{v}} (f : P ⟶ Q) :
    (qCatAction K A).map (ofHom f).op =
      ofHom ((K.cotensor Q.obj A).restrict (K.cotensor P.obj A) f.hom) :=
  qCatAction_map K A f

example {I J : Type v} [SmallCategory I] [SmallCategory J] {f g : I ⥤ J} (η : f ⟶ g) :
    (catAction K A).map₂ (Bicategory.Opposite.op2 η.toCatHom₂) =
      (qCatAction K A).map₂ (Bicategory.Opposite.op2 (nerveCellQCat η)) :=
  catAction_map₂ K A η

private theorem collapse : GaloisConnection (fun _ : Fin 2 => (0 : Fin 1))
    (fun _ : Fin 1 => (1 : Fin 2)) := by
  intro x y
  change (0 ≤ y ↔ x ≤ 1)
  omega

example : collapse.monotone_l.functor.obj 0 = collapse.monotone_l.functor.obj 1 := rfl

example : collapse.monotone_u.functor.obj (collapse.monotone_l.functor.obj 0) ≠ 0 := by
  change (1 : Fin 2) ≠ 0
  decide

noncomputable example {D : Type u} [Category.{0} D] [SimplicialCategory D] (M : InfinityCosmos D) (B : D) :
    Bicategory.Adjunction
      (restriction M B (nerveMap collapse.monotone_u.functor))
      (restriction M B (nerveMap collapse.monotone_l.functor)) :=
  inducedAdjunction M B collapse.adjunction

end LeanFormalizations.InfinityCosmos.NerveRestrictionTests
