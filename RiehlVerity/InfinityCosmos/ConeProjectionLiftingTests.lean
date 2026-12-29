module

import RiehlVerity.InfinityCosmos.ConeProjectionLifting

/-! # Family tests using the inclusion of the diagram into the ordinary join -/

open CategoryTheory Bicategory SimplicialCategory SSet
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.ConeProjectionLiftingTests

open LeanFormalizations.Quasicategories HomotopyTwoCategory AbsoluteLifting DiagramLimits
open ConeProjectionLifting

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (J : SSet.{v}) (A : C) {D : C} (d : D ⟶ (K.cotensor J A).obj)

local notation "N" => diagrams K (simplicialJoin Δ[0] J) A
local notation "π" => ofHom (SimplicialCotensor.restrict (K.cotensor (simplicialJoin Δ[0] J) A)
  (K.cotensor J A) (simplicialJoinInr Δ[0] J))

theorem strict_iff :
    HasLimit K J A (ofHom d) ↔ ∃ (j : of D ⟶ N) (w : j ≫ π = ofHom d),
      ∀ (X : HomotopyTwoCategory C) (h : X ⟶ of D) (k : X ⟶ N),
        Function.Bijective (rightFactor (RightLift.mk j (eqToHom w)) h k) := by
  rw [hasLimit_iff]
  constructor
  · rintro ⟨i, ε, ⟨H⟩⟩
    obtain ⟨j, w, _, _, t⟩ := strictify K J A d H
    exact ⟨j, w, (isAbsKan_iff_bijective_rightFactor _).mp t⟩
  · rintro ⟨j, w, t⟩
    exact ⟨j, eqToHom w, (isAbsKan_iff_bijective_rightFactor _).mpr t⟩

theorem obstruction {i : of D ⟶ N} {ε : i ≫ π ⟶ ofHom d} (h : ¬IsIso ε) :
    ¬Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) :=
  fun ⟨H⟩ ↦ h (isIso K J A d H)

theorem recover {i : of D ⟶ N} {ε : i ≫ π ⟶ ofHom d}
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) :
    ∃ (j : of D ⟶ N) (w : j ≫ π = ofHom d) (β : i ≅ j),
      β.hom ▷ π ≫ eqToHom w = ε ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk j (eqToHom w))) :=
  strictify K J A d H

end LeanFormalizations.InfinityCosmos.ConeProjectionLiftingTests
