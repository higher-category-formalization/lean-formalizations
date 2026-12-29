module

import RiehlVerity.InfinityCosmos.CommaReflection

/-!
# Recover reflection from representable full faithfulness and image universality

Test each orientation on the specified cone, then specialize the joint obstruction
to the initial simplicial set.
-/

open CategoryTheory Bicategory SimplicialCategory
open scoped CategoryTheory.Limits

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaReflectionTests

open HomotopyTwoCategory AbsoluteLifting

section Positive

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {A B D : C} (f : A ⟶ B)
    (hf : ∀ X : C, Nonempty (hFunPostcomp X f).FullyFaithful)

include hf

section External

open DiagramLimits SimplicialCotensor

variable (J : SSet.{v}) {d : of D ⟶ diagrams K J A} {s : of D ⟶ of A}

theorem cones (ρ : s ≫ constant K J A ⟶ d)
    (H : IsLimit K J B (d ≫ (action (K.cotensor J)).map (ofHom f)) (s ≫ ofHom f)
      (mapCone K J (ofHom f) ρ)) : IsLimit K J A d s ρ :=
  CommaReflection.limit K f
    ((fullyFaithfulCommaCriterion K f).2.2.mp ((fullyFaithfulCommaCriterion K f).2.1.mpr hf))
    J ρ ((rightLifting_isAbsKan_iff_commaSliceEquivalence K _ _ _ _).mp H)

theorem cocones (η : d ⟶ s ≫ constant K J A)
    (H : IsColimit K J B (d ≫ (action (K.cotensor J)).map (ofHom f)) (s ≫ ofHom f)
      (mapCocone K J (ofHom f) η)) : IsColimit K J A d s η :=
  CommaReflection.colimit K f
    ((fullyFaithfulCommaCriterion K f).2.2.mp ((fullyFaithfulCommaCriterion K f).2.1.mpr hf))
    J η ((leftLifting_isAbsKan_iff_commaSliceEquivalence K _ _ _ _).mp H)

end External

open InternalFullyFaithfulReflection InternalDiagramRestriction InternalConeRestriction

variable [Limits.HasBinaryProducts C] (S : K.CartesianClosed) {T : C} (hT : Limits.IsTerminal T)
    {J : C} {d : of D ⟶ of (diagrams S J A)} {s : of D ⟶ of A}

theorem internal (ρ : s ≫ constant₂ S hT J A ⟶ d)
    (H : IsLimit S hT (mapCone S hT f ρ)) : IsLimit S hT ρ :=
  CommaReflection.internalLimit K f
    ((fullyFaithfulCommaCriterion K f).2.2.mp ((fullyFaithfulCommaCriterion K f).2.1.mpr hf))
    S hT ρ ((rightLifting_isAbsKan_iff_commaSliceEquivalence K _ _ _ _).mp H)

theorem cointernal (η : d ⟶ s ≫ constant₂ S hT J A)
    (H : IsColimit S hT (mapCocone S hT f η)) : IsColimit S hT η :=
  CommaReflection.internalColimit K f
    ((fullyFaithfulCommaCriterion K f).2.2.mp ((fullyFaithfulCommaCriterion K f).2.1.mpr hf))
    S hT η ((leftLifting_isAbsKan_iff_commaSliceEquivalence K _ _ _ _).mp H)

end Positive

open DiagramLimits SimplicialCotensor SSet

local notation "Q" => quasicategoryInfinityCosmos

theorem fails :
    ∃ (A B : QCat.{0}) (f : A ⟶ B) (d : of A ⟶ diagrams Q (⊥_ SSet) A) (s : of A ⟶ of A)
      (ρ : s ≫ constant Q (⊥_ SSet) A ⟶ d) (η : d ⟶ s ≫ constant Q (⊥_ SSet) A),
      (∀ X : QCat.{0}, Nonempty (hFunPostcomp X f).FullyFaithful) ∧
      IsLimit Q (⊥_ SSet) A d s ρ ∧ IsColimit Q (⊥_ SSet) A d s η ∧
      ¬ IsLimit Q (⊥_ SSet) B (d ≫ (action ((Q).cotensor (⊥_ SSet))).map (ofHom f))
        (s ≫ ofHom f) (mapCone Q (⊥_ SSet) (ofHom f) ρ) ∧
      ¬ IsColimit Q (⊥_ SSet) B (d ≫ (action ((Q).cotensor (⊥_ SSet))).map (ofHom f))
        (s ≫ ofHom f) (mapCocone Q (⊥_ SSet) (ofHom f) η) := by
  obtain ⟨A, B, f, d, s, ρ, η, hf, H⟩ :=
    CommaReflection.failure (J := ⊥_ SSet) Limits.initialIsInitial
  exact ⟨A, B, f, d, s, ρ, η, fun X ↦
    (fullyFaithful_postcomp_iff_hFunPostcomp Q f X).mp (hf X), H⟩

end LeanFormalizations.InfinityCosmos.CommaReflectionTests
