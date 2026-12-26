module

import LeanFormalizations.CategoryTheory.BicategoricalIsofibration
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! Ordinary-import regression. The exact generic prescribed boundary and image
equations are independently used through the public API. The actual moving
Cat endpoints and positive/negative controls are retained verbatim. -/

open CategoryTheory Bicategory

noncomputable section

namespace LeanFormalizations.BicategoricalIsofibration

universe u₁ u₂ v₁ v₂ u v w

section GenericClient

variable {C : Type u₁} [Category.{v₁} C]
  {E : Type u₂} [Category.{v₂} E]

example (F : C ⥤ E) : LiftTarget F ↔ LiftSource F :=
  liftTarget_iff_liftSource F

variable {D : Type u} [Bicategory.{w,v} D] {a b : D}

example (f : b ⟶ a) (H : IsIsofibration f) (z : D)
    (y : z ⟶ b) (x : z ⟶ a) (α : y ≫ f ≅ x) :
    ∃ (y' : z ⟶ b) (h : y' ≫ f = x) (β : y ≅ y'),
      Bicategory.whiskerRightIso β f ≪≫ eqToIso h = α :=
  (isIsofibration_iff_target f).mp H z y x α

example (f : b ⟶ a) (H : IsIsofibration f) (z : D)
    (y : z ⟶ b) (x : z ⟶ a) (α : x ≅ y ≫ f) :
    ∃ (y' : z ⟶ b) (h : y' ≫ f = x) (β : y' ≅ y),
      (eqToIso h).symm ≪≫ Bicategory.whiskerRightIso β f = α :=
  (isIsofibration_iff_source f).mp H z y x α

example [Bicategory.Strict D] (b : D) : IsIsofibration (𝟙 b) :=
  isIsofibration_id b

end GenericClient

/-! Concrete moving endpoints in Cat. The two constant functors to the
codiscrete two-object category are isomorphic, but genuinely unequal.
The identity lifts the actual moving isomorphism; the inclusion selecting
one object cannot lift a specified isomorphism to the other object. This
distinguishes strict boundary lifting from lifting only up to isomorphism. -/

namespace Moving

private abbrev Point := Cat.of (Fin 1)
private abbrev TwoIso := Cat.of (Codiscrete Bool)

private abbrev first : Point ⟶ TwoIso :=
  ((Functor.const (Fin 1)).obj (Codiscrete.mk false)).toCatHom

private abbrev second : Point ⟶ TwoIso :=
  ((Functor.const (Fin 1)).obj (Codiscrete.mk true)).toCatHom

private def movingIso : first ≫ 𝟙 TwoIso ≅ second :=
  Cat.Hom.isoMk (Codiscrete.natIso
    (F := (first ≫ 𝟙 TwoIso).toFunctor) (G := second.toFunctor))

private theorem actualBoundaryChanges : first ≫ 𝟙 TwoIso ≠ second := by
  intro h
  have e := congrArg (fun F : Point ⟶ TwoIso =>
    (F.toFunctor.obj (0 : Fin 1)).as) h
  change false = true at e
  cases e

private theorem identityLiftsMoving :
    ∃ (y' : Point ⟶ TwoIso) (h : y' ≫ 𝟙 TwoIso = second) (β : first ≅ y'),
      first ≫ 𝟙 TwoIso ≠ second ∧ first ≠ y' ∧
        Bicategory.whiskerRightIso β (𝟙 TwoIso) ≪≫ eqToIso h = movingIso := by
  obtain ⟨y', h, β, e⟩ :=
    (isIsofibration_iff_target (𝟙 TwoIso)).mp (isIsofibration_id TwoIso)
      Point first second movingIso
  exact ⟨y', h, β, actualBoundaryChanges,
    fun k => actualBoundaryChanges ((congrArg (· ≫ 𝟙 TwoIso) k).trans h), e⟩

private def inclusionIso : 𝟙 Point ≫ first ≅ second :=
  Cat.Hom.isoMk (Codiscrete.natIso
    (F := (𝟙 Point ≫ first).toFunctor) (G := second.toFunctor))

private theorem inclusionNotIsofibration : ¬ IsIsofibration first := by
  intro H
  obtain ⟨y', h, _, _⟩ :=
    (isIsofibration_iff_target first).mp H Point (𝟙 Point) second inclusionIso
  have e := congrArg (fun F : Point ⟶ TwoIso =>
    (F.toFunctor.obj (0 : Fin 1)).as) h
  change false = true at e
  cases e

private theorem inclusionNotIsofibration_source :
    ¬ (∀ (z : Cat) (y : z ⟶ Point) (x : z ⟶ TwoIso) (α : x ≅ y ≫ first),
        ∃ (y' : z ⟶ Point) (h : y' ≫ first = x) (β : y' ≅ y),
          (eqToIso h).symm ≪≫ Bicategory.whiskerRightIso β first = α) :=
  fun H => inclusionNotIsofibration ((isIsofibration_iff_source first).mpr H)

end Moving

end LeanFormalizations.BicategoricalIsofibration

#print axioms LeanFormalizations.BicategoricalIsofibration.Moving.actualBoundaryChanges
#print axioms LeanFormalizations.BicategoricalIsofibration.Moving.identityLiftsMoving
#print axioms LeanFormalizations.BicategoricalIsofibration.Moving.inclusionNotIsofibration
#print axioms LeanFormalizations.BicategoricalIsofibration.Moving.inclusionNotIsofibration_source

end
