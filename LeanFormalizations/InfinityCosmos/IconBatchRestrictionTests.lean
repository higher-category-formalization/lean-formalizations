module

import LeanFormalizations.InfinityCosmos.IconBatchRestriction

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty SSet HomotopicalAlgebra
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories.IconBatchRestrictionTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {α : Type v} {K L : α → SSet.{u}} {r : ∀ a, K a ⟶ L a}
  {X Y C D R : SCat.{u}} {f : X ⟶ Y}
  (c : AttachCells.{w} (fun a ↦ walkingSimplicialArrow.map (r a)) f)
  {k : R ⟶ X} {p : C ⟶ D} {φ : Y → C} (b : RelativeBoundary (k ≫ f) p φ)

include c in
/-- With no occurrences even nonmonic generators and arbitrary hom maps are allowed. -/
theorem empty [IsEmpty c.ι] : (monomorphisms SSet).rlp (stageRestriction f b) :=
  Icon.stage_trivial c b (fun a ↦ isEmptyElim a) (fun a ↦ isEmptyElim a)

include c in
theorem iso (hm : ∀ a, Mono (r a)) (hq : ∀ x y : D, Quasicategory (x ⟶[SSet] y))
    (hp : ∀ x y : C, quasicategoryIsofibrations (p.map x y)) :
    quasicategoryIsofibrations (stageRestriction f b) :=
  categoricalFibrations_le_quasicategoryIsofibrations _
    (Icon.stage_categorical c b (fun a ↦ hm (c.π a)) (fun _ ↦ hq _ _) (fun _ ↦ hp _ _))

include c in
theorem relative (hm : ∀ a, Mono (r a))
    (hp : ∀ x y : C, (monomorphisms SSet).rlp (p.map x y))
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (s : A ⟶ strictExtensionSpace b)
    (t : B ⟶ strictExtensionSpace (shrinkBoundary f b))
    (h : s ≫ stageRestriction f b = i ≫ t) :
    ∃ m : B ⟶ strictExtensionSpace b, i ≫ m = s ∧ m ≫ stageRestriction f b = t ∧
      (m ≫ strictExtensionForget b) ≫ post φ p = constantMap B b.lower b.lower_obj ∧
      (m ≫ strictExtensionForget b) ≫ pre φ (k ≫ f) = constantMap B b.old b.old_obj := by
  have := Icon.stage_trivial c b (fun a ↦ hm (c.π a)) (fun _ ↦ hp _ _)
    i (inferInstanceAs (Mono i))
  have sq : CommSq s i (stageRestriction f b) t := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right, strictExtension_post b _, strictExtension_pre b _⟩

end

end LeanFormalizations.Quasicategories.IconBatchRestrictionTests
