module

import RiehlVerity.InfinityCosmos.TerminalCones
import all RiehlVerity.InfinityCosmos.ConeRepresentabilityTests

/-!
# Actual points, changes of parameter and universal factorizations
-/

open CategoryTheory Limits Bicategory SimplicialCategory
open scoped MonoidalCategory

universe u v

namespace LeanFormalizations.InfinityCosmos.TerminalConesTests

open HomotopyTwoCategory AbsoluteLifting

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {K : InfinityCosmos D}
    {T A C X : D} (hT : IsTerminal T)

section

open DiagramLimits

theorem points (K : InfinityCosmos D) (A : D) (d : T ⟶ (K.cotensor (𝟙_ SSet.{v}) A).obj) :
    let δ := (K.cotensor (𝟙_ SSet.{v}) A).diagonal
    (∃ i : of T ⟶ of (comma K δ d), IsTerminalElement hT i) ∧
      (∃ i : of T ⟶ of (comma K d δ), IsInitialElement hT i) := by
  obtain ⟨s, hr, hl⟩ := ConeRepresentabilityTests.unitWeight K A T d
  exact ⟨(hasLimit_iff_terminalCone K _ A hT d).mp
            ((hasLimit_iff_rightRepresentable K _ A d).mpr ⟨s, hr⟩),
    (hasColimit_iff_initialCocone K _ A hT d).mp
            ((hasColimit_iff_leftRepresentable K _ A d).mpr ⟨s, hl⟩)⟩

theorem changeBase (K : InfinityCosmos D) (J : SSet.{v}) (A : D)
    (d : C ⟶ (K.cotensor J A).obj) (h : X ⟶ C) :
    let δ := (K.cotensor J A).diagonal
    ((CommaRightSection.commaOver K δ d).HasFiberedTerminal →
      (CommaRightSection.commaOver K δ (h ≫ d)).HasFiberedTerminal) ∧
    ((CommaLeftSection.commaOver K δ d).HasFiberedInitial →
      (CommaLeftSection.commaOver K δ (h ≫ d)).HasFiberedInitial) := by
  constructor
  · intro ht
    obtain ⟨s, hs⟩ := (hasLimit_iff_rightRepresentable K J A d).mp
      ((hasLimit_iff_fiberedTerminal K J A d).mpr ht)
    exact (hasLimit_iff_fiberedTerminal K J A _).mp
      ((hasLimit_iff_rightRepresentable K J A _).mpr ⟨h ≫ s, hs.restrict h⟩)
  · intro hi
    obtain ⟨s, hs⟩ := (hasColimit_iff_leftRepresentable K J A d).mp
      ((hasColimit_iff_fiberedInitial K J A d).mpr hi)
    exact (hasColimit_iff_fiberedInitial K J A _).mp
      ((hasColimit_iff_leftRepresentable K J A _).mpr ⟨h ≫ s, hs.restrict h⟩)

end

open InternalDiagramRestriction InternalConeRestriction

variable [HasBinaryProducts D] (P : CartesianClosed K) (J A : D) (d : T ⟶ diagrams P J A)

theorem cone (i : of T ⟶ of (comma K (constant P hT J A) d)) (h : IsTerminalElement hT i) :
    let s := i ≫ ofHom (commaP0 K (constant P hT J A) d)
    ∃ ρ : s ≫ constant₂ P hT J A ⟶ ofHom d, Arrow.mk ρ = Arrow.mk (i ◁
        commaCell K (constant P hT J A) d) ∧
      ∀ (Y : HomotopyTwoCategory D) (k : Y ⟶ of T) (b : Y ⟶ of A)
        (χ : b ≫ constant₂ P hT J A ⟶ k ≫ ofHom d),
        ∃! β, rightFactor (RightLift.mk s ρ) k b β = χ := by
  obtain ⟨ρ, e, u⟩ := isLimit_of_terminalCone P hT J A d i h
  exact ⟨ρ, e, fun Y k b χ ↦ ((isAbsKan_iff_bijective_rightFactor _).mp u Y k b).existsUnique χ⟩

theorem cocone (i : of T ⟶ of (comma K d (constant P hT J A))) (h : IsInitialElement hT i) :
    let s := i ≫ ofHom (commaP1 K d (constant P hT J A))
    ∃ η : ofHom d ⟶ s ≫ constant₂ P hT J A, Arrow.mk η = Arrow.mk (i ◁
        commaCell K d (constant P hT J A)) ∧
      ∀ (Y : HomotopyTwoCategory D) (k : Y ⟶ of T) (b : Y ⟶ of A)
        (χ : k ≫ ofHom d ⟶ b ≫ constant₂ P hT J A),
        ∃! β, leftFactor (LeftLift.mk s η) k b β = χ := by
  obtain ⟨η, e, u⟩ := isColimit_of_initialCocone P hT J A d i h
  exact ⟨η, e, fun Y k b χ ↦ ((isAbsKan_iff_bijective_leftFactor _).mp u Y k b).existsUnique χ⟩

end LeanFormalizations.InfinityCosmos.TerminalConesTests
