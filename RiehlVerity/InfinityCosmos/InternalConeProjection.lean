module

public import RiehlVerity.InfinityCosmos.TerminalCones
public import RiehlVerity.InfinityCosmos.CommaCodomainLifting
public import RiehlVerity.InfinityCosmos.DiagramLimits

/-!
# Limits and colimits indexed by an internal ∞-category

Riehl and Verity, [Elements, Exercise 4.3.ii](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=131),
p. 117, and [4.3.4–5, pp. 109–110](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=123).
Following footnote 3, take the object of cones to be the comma object
of the internal constant diagram functor Δ against the identity. Its
codomain projection plays the role of restriction, with no assumption
of joins of internal indexing objects. The projection for cocones
is the domain projection of the comma object of the identity against Δ.

Strict replacement uses Mathlib's [uniqueness of Kan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L264-L290)
by Yuma Mizuno (copyright 2023), Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Bicategory SimplicialCategory Limits
universe v u

namespace LeanFormalizations.InfinityCosmos.InternalConeRestriction

open HomotopyTwoCategory InternalDiagramRestriction AbsoluteLifting AbsoluteLiftingAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
    {K : InfinityCosmos C} (P : CartesianClosed K) {T : C} (hT : IsTerminal T)
    (J A : C) {X : C}

local notation "R" => diagrams P J A
local notation "F" => constant P hT J A
local notation "G" => constant₂ P hT J A
local notation "N" => of (comma K F (𝟙 _))
local notation "π" => ofHom (commaP1 K F (𝟙 _))

/-- An internally indexed family admits a limit just when it has an absolute
right lifting through the projection from the object of cones. -/
theorem hasLimit_iff_projection (d : X ⟶ R) :
    (∃ (s : of X ⟶ of A) (ρ : s ≫ G ⟶ ofHom d), IsLimit P hT ρ) ↔
      ∃ (i : of X ⟶ N) (ε : i ≫ π ⟶ ofHom d), Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) :=
  CommaCodomainLifting.exists_iff K F d

/-- The comparison is invertible even for a Kan lift without absoluteness. -/
theorem projection_isIso (d : X ⟶ R) {i : of X ⟶ N} {ε : i ≫ π ⟶ ofHom d}
    (h : RightLift.IsKan (RightLift.mk i ε)) : IsIso ε :=
  CommaCodomainLifting.isIso K F d h

/-- Replace a given absolute lift by a strictly commuting one. The
isomorphism is in the category of lifts, so it respects the lifting cell. -/
theorem projection_strict (d : X ⟶ R) {i : of X ⟶ N} {ε : i ≫ π ⟶ ofHom d}
    (h : RightLift.IsAbsKan (RightLift.mk i ε)) :
    ∃ (j : of X ⟶ N) (e : j ≫ π = ofHom d),
      Nonempty (RightLift.IsAbsKan (RightLift.mk j (eqToHom e))) ∧
      Nonempty (RightLift.mk i ε ≅ RightLift.mk j (eqToHom e)) := by
  obtain ⟨u⟩ := CommaCodomainLifting.project K F d h
  obtain ⟨x, _, ⟨v⟩⟩ := CommaCodomainLifting.named K F d u
  exact ⟨x.hom, x.fac₁, ⟨v⟩, ⟨RightLift.IsKan.uniqueUpToIso h.isKan v.isKan⟩⟩

private theorem limits_id :
    (∃ (s : of R ⟶ of A) (ρ : s ≫ G ⟶ ofHom (𝟙 R)), IsLimit P hT ρ) ↔
      ∃ r : of R ⟶ of A, Nonempty (Bicategory.Adjunction G r) := by
  constructor
  · rintro ⟨s, ρ, u⟩
    obtain ⟨a, _⟩ := (counit_iff_isAbsoluteRightLift (f := G) (r := s) ρ).mpr u
    exact ⟨s, ⟨a⟩⟩
  · rintro ⟨r, ⟨a⟩⟩
    exact ⟨r, a.counit, (counit_iff_isAbsoluteRightLift a.counit).mp ⟨a, rfl⟩⟩

/-- The internal constant functor has a right adjoint precisely when
the projection from cones has a right adjoint over the diagram object. -/
theorem limits_iff_fiberedTerminal :
    (∃ r : of R ⟶ of A, Nonempty (Bicategory.Adjunction G r)) ↔
      (CommaRightSection.commaOver K F (𝟙 R)).HasFiberedTerminal :=
  (limits_id P hT J A).symm.trans (hasLimit_iff_fiberedTerminal P hT J A (𝟙 R))

/-- Testing all families is equivalent to a right adjoint to the internal
constant diagram functor. Testing the identity family suffices. -/
theorem allLimits_iff_adjoint :
    (∀ (Y : C) (d : Y ⟶ R),
      ∃ (s : of Y ⟶ of A) (ρ : s ≫ G ⟶ ofHom d), IsLimit P hT ρ) ↔
      ∃ r : of R ⟶ of A, Nonempty (Bicategory.Adjunction G r) := by
  constructor
  · exact fun h ↦ (limits_id P hT J A).mp (h R (𝟙 R))
  · rintro ⟨r, ⟨a⟩⟩ Y d
    exact ⟨_, _, ⟨rightOfAdjunction a (ofHom d)⟩⟩

private theorem colimits_id :
    (∃ (s : of R ⟶ of A) (η : ofHom (𝟙 R) ⟶ s ≫ G), IsColimit P hT η) ↔
      ∃ r : of R ⟶ of A, Nonempty (Bicategory.Adjunction r G) := by
  constructor
  · rintro ⟨s, η, u⟩
    obtain ⟨a, _⟩ := (unit_iff_isAbsoluteLeftLift (f := s) (r := G) η).mpr u
    exact ⟨s, ⟨a⟩⟩
  · rintro ⟨r, ⟨a⟩⟩
    exact ⟨r, a.unit, (unit_iff_isAbsoluteLeftLift a.unit).mp ⟨a, rfl⟩⟩

/-- The internal constant functor has a left adjoint precisely when
the projection from cocones has a left adjoint over the diagram object. -/
theorem colimits_iff_fiberedInitial :
    (∃ r : of R ⟶ of A, Nonempty (Bicategory.Adjunction r G)) ↔
      (CommaLeftSection.commaOver K F (𝟙 R)).HasFiberedInitial :=
  (colimits_id P hT J A).symm.trans (hasColimit_iff_fiberedInitial P hT J A (𝟙 R))

/-- Testing all families is equivalent to a left adjoint to the internal
constant diagram functor. Testing the identity family suffices. -/
theorem allColimits_iff_adjoint :
    (∀ (Y : C) (d : Y ⟶ R),
      ∃ (s : of Y ⟶ of A) (η : ofHom d ⟶ s ≫ G), IsColimit P hT η) ↔
      ∃ r : of R ⟶ of A, Nonempty (Bicategory.Adjunction r G) := by
  constructor
  · exact fun h ↦ (colimits_id P hT J A).mp (h R (𝟙 R))
  · rintro ⟨r, ⟨a⟩⟩ Y d
    exact ⟨_, _, ⟨leftOfAdjunction a (ofHom d)⟩⟩

end LeanFormalizations.InfinityCosmos.InternalConeRestriction
