module

import LeanFormalizations.Quasicategories.PresheafExtensionMonomorphisms

open CategoryTheory Limits Opposite LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace LeanFormalizations.Regression.PresheafExtensionMonomorphisms

example {C : Type u} [SmallCategory C] (A : SimplexCategory ⥤ Cᵒᵖ ⥤ Type u)
    [Mono (coprod.desc (A.map (SimplexCategory.δ (0 : Fin 2)))
      (A.map (SimplexCategory.δ (1 : Fin 2))))] :
    ((SSet.stdSimplex.{u}).leftKanExtension A).PreservesMonomorphisms :=
  (preservesMonomorphisms_presheafExtension_iff A).2 inferInstance

-- The standard simplex diagram extends to the identity on simplicial sets.
-- Its two specified endpoint maps give a monomorphism from the coproduct.
example :
    Mono (coprod.desc (SSet.stdSimplex.{0}.map (SimplexCategory.δ (0 : Fin 2)))
      (SSet.stdSimplex.{0}.map (SimplexCategory.δ (1 : Fin 2)))) := by
  apply (preservesMonomorphisms_presheafExtension_iff
    (C := SimplexCategory) SSet.stdSimplex.{0}).1
  let Y : SimplexCategory ⥤ SSet.{0} := uliftYoneda.{0, 0, 0}
  let e : 𝟭 SSet.{0} ≅ Y.leftKanExtension Y :=
    Presheaf.uniqueExtensionAlongULiftYoneda.{0, 0, 0} (𝟭 SSet.{0}) (Functor.rightUnitor Y).symm
  exact Functor.PreservesMonomorphisms.of_iso e

private abbrev Site := Discrete (PUnit : Type)

private abbrev point : Siteᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

private abbrev constantPoint : SimplexCategory ⥤ Siteᵒᵖ ⥤ Type :=
  (Functor.const _).obj point

-- The two cofaces of the constant point diagram induce the fold map.
-- The two coproduct legs give different values in the constant Boolean presheaf.
example : ¬ ((SSet.stdSimplex.{0}).leftKanExtension constantPoint).PreservesMonomorphisms := by
  intro h
  let _ : Mono (coprod.desc (𝟙 point) (𝟙 point)) :=
    (preservesMonomorphisms_presheafExtension_iff constantPoint).1 h
  have same : (coprod.inl : point ⟶ point ⨿ point) = coprod.inr :=
    (cancel_mono (coprod.desc (𝟙 point) (𝟙 point))).1 (by simp)
  let colors : Siteᵒᵖ ⥤ Type := (Functor.const _).obj Bool
  let f : point ⟶ colors := (Functor.const _).map (↾fun _ ↦ false)
  let g : point ⟶ colors := (Functor.const _).map (↾fun _ ↦ true)
  have sameColor : f = g := by
    simpa only [coprod.inl_desc, coprod.inr_desc] using
      congrArg (· ≫ coprod.desc f g) same
  have value := congrArg (fun m : point ⟶ colors ↦ m.app (op (Discrete.mk PUnit.unit)) PUnit.unit)
    sameColor
  exact (by decide : false ≠ true) value

#print axioms preservesMonomorphisms_presheafExtension_iff

end LeanFormalizations.Regression.PresheafExtensionMonomorphisms
