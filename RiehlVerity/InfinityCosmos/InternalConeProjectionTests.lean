module

import RiehlVerity.InfinityCosmos.InternalConeProjection

/-! # Strict lifts and actual adjunctions in the enriched slice -/

open CategoryTheory Bicategory SimplicialCategory Limits
universe v u

namespace LeanFormalizations.InfinityCosmos.InternalConeProjectionTests

open InternalConeRestriction

open HomotopyTwoCategory InternalDiagramRestriction AbsoluteLifting AbsoluteLiftingAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
    {K : InfinityCosmos C} (P : CartesianClosed K) {T : C} (hT : IsTerminal T)
    (J A : C) {X : C}

local notation "R" => diagrams P J A
local notation "F" => constant P hT J A
local notation "G" => constant₂ P hT J A
local notation "N" => of (comma K F (𝟙 _))
local notation "π" => ofHom (commaP1 K F (𝟙 _))

theorem comparison (d : X ⟶ R)
    (u : ∃ (s : of X ⟶ of A) (ρ : s ≫ G ⟶ ofHom d), IsLimit P hT ρ) :
    ∃ (i j : of X ⟶ N) (ε : i ≫ π ⟶ ofHom d) (e : j ≫ π = ofHom d) (τ : i ⟶ j),
      IsIso ε ∧ τ ▷ π ≫ eqToHom e = ε ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk j (eqToHom e))) := by
  obtain ⟨i, ε, ⟨h⟩⟩ := (hasLimit_iff_projection P hT J A d).mp u
  obtain ⟨j, e, v, ⟨t⟩⟩ := projection_strict P hT J A d h
  exact ⟨i, j, ε, e, t.hom.left, projection_isIso P hT J A d h.isKan, t.hom.w, v⟩

theorem cones_over_diagrams :
    (∀ (Y : C) (d : Y ⟶ R),
      ∃ (s : of Y ⟶ of A) (ρ : s ≫ G ⟶ ofHom d), IsLimit P hT ρ) ↔
    ∃ r : of (Slice.identity K R) ⟶ of (CommaRightSection.commaOver K F (𝟙 R)),
      Nonempty (Bicategory.Adjunction
        (ofHom (CommaRightSection.commaOver K F (𝟙 R)).toIdentity) r) :=
  (allLimits_iff_adjoint P hT J A).trans (limits_iff_fiberedTerminal P hT J A)

theorem cocones_over_diagrams :
    (∀ (Y : C) (d : Y ⟶ R),
      ∃ (s : of Y ⟶ of A) (η : ofHom d ⟶ s ≫ G), IsColimit P hT η) ↔
    ∃ r : of (Slice.identity K R) ⟶ of (CommaLeftSection.commaOver K F (𝟙 R)),
      Nonempty (Bicategory.Adjunction r
        (ofHom (CommaLeftSection.commaOver K F (𝟙 R)).toIdentity)) :=
  (allColimits_iff_adjoint P hT J A).trans (colimits_iff_fiberedInitial P hT J A)

end LeanFormalizations.InfinityCosmos.InternalConeProjectionTests
