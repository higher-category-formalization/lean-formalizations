module

import LeanFormalizations.InfinityCosmos.IconTransfiniteRestriction
import LeanFormalizations.Quasicategories.CategoricalEquivalences

open CategoryTheory Limits EnrichedCategory MonoidalCategory SSet
open scoped Simplicial

universe u w

namespace LeanFormalizations.Quasicategories.IconTransfiniteRestrictionTests

open RightMappingComparison FixedFunctionMappingSpace
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {A B C D : SCat.{u}} {f : A ⟶ B} (p : C ⟶ D)
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  (c : TransfiniteCompositionOfShape J f)

theorem joyal
    (h : ∀ j : J, ¬ IsMax j → ∀ φ : c.F.obj (Order.succ j) → C,
      categoricalFibrations (enrichedComparison (c.F.map (homOfLE (Order.le_succ j))) p φ))
    (φ : B → C) : categoricalFibrations (enrichedComparison f p φ) :=
  Icon.transfinite_rlp c p categoricalAnodyneExtensions h φ

theorem relative
    (h : ∀ j : J, ¬ IsMax j → ∀ φ : c.F.obj (Order.succ j) → C,
      (MorphismProperty.monomorphisms SSet).rlp
        (enrichedComparison (c.F.map (homOfLE (Order.le_succ j))) p φ))
    (φ : B → C) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (s : K ⟶ space φ)
    (a : L ⟶ space (φ ∘ f.obj)) (y : L ⟶ space (p.obj ∘ φ))
    (e : a ≫ post _ p = y ≫ pre _ f)
    (ha : s ≫ pre φ f = i ≫ a) (hy : s ≫ post φ p = i ≫ y) :
    ∃ z : L ⟶ space φ, i ≫ z = s ∧ z ≫ pre φ f = a ∧ z ≫ post φ p = y := by
  have := Icon.transfinite_rlp c p (MorphismProperty.monomorphisms SSet) h φ
    i (inferInstanceAs (Mono i))
  have sq : CommSq s i (enrichedComparison f p φ) (pullback.lift a y e) := by
    constructor
    apply pullback.hom_ext
    · rw [Category.assoc, enrichedComparison_fst, Category.assoc, pullback.lift_fst, ha]
    · rw [Category.assoc, enrichedComparison_snd, Category.assoc, pullback.lift_snd, hy]
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · rw [← enrichedComparison_fst f p φ, ← Category.assoc, sq.fac_right, pullback.lift_fst]
  · rw [← enrichedComparison_snd f p φ, ← Category.assoc, sq.fac_right, pullback.lift_snd]

/-- A single stage has no successor assumption. -/
theorem identity (φ : B → C) {K L : SSet.{u}} (i : K ⟶ L) :
    HasLiftingProperty i (enrichedComparison (𝟙 B) p φ) := by
  let d := TransfiniteCompositionOfShape.ofComposableArrows (ComposableArrows.mk₀ B)
  apply Icon.transfinite d p i _ φ
  intro j hj
  exact (hj (by intro k _; omega)).elim

theorem two {M : SCat.{u}} (g : A ⟶ M) (h : M ⟶ B)
    {K L : SSet.{u}} (i : K ⟶ L)
    (u₀ : ∀ φ : M → C, HasLiftingProperty i (enrichedComparison g p φ))
    (u₁ : ∀ φ : B → C, HasLiftingProperty i (enrichedComparison h p φ))
    (φ : B → C) : HasLiftingProperty i (enrichedComparison (g ≫ h) p φ) := by
  let d := TransfiniteCompositionOfShape.ofComposableArrows (ComposableArrows.mk₂ g h)
  apply Icon.transfinite d p i _ φ
  intro j hj
  have e : j = 0 ∨ j = 1 := by
    have : (0 : Fin (2+1)).val = 0 := rfl
    have : (1 : Fin (2+1)).val = 1 := rfl
    by_contra e
    exact hj (by intro k _; omega)
  rcases e with rfl | rfl
  · exact u₀
  · exact u₁

end

end LeanFormalizations.Quasicategories.IconTransfiniteRestrictionTests
