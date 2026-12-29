module

import RiehlVerity.InfinityCosmos.CommaCodomainLifting
import RiehlVerity.InfinityCosmos.DiagramLimits

/-! Test named lifts, arbitrary projections, the obstruction and a diagonal consumer. -/

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaCodomainLiftingTests

open HomotopyTwoCategory AbsoluteLifting CommaCodomainLifting

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
  {A B C : D} (f : B ⟶ A) (g : C ⟶ A)

local notation "P" => of (comma K f (𝟙 A))
local notation "p₀" => ofHom (commaP0 K f (𝟙 A))
local notation "p₁" => ofHom (commaP1 K f (𝟙 A))

theorem strictName {r : of C ⟶ of B} {ρ : r ≫ ofHom f ⟶ ofHom g}
    (H : RightLift.IsAbsKan (RightLift.mk r ρ)) :
    ∃ i : of C ⟶ P, i ≫ p₀ = r ∧ ∃ e : i ≫ p₁ = ofHom g,
      Nonempty (RightLift.IsAbsKan (RightLift.mk i (eqToHom e))) ∧
      Arrow.mk (i ◁ commaCell K f (𝟙 A)) = Arrow.mk (ρ ≫ (ρ_ (ofHom g)).inv) := by
  obtain ⟨a, w, h⟩ := named K f g H
  refine ⟨a.hom, a.fac₀, a.fac₁, h, ?_⟩
  rw [← w, commaPastedCell]
  erw [Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rfl

theorem probe {i : of C ⟶ P} {ε : i ≫ p₁ ⟶ ofHom g}
    (H : RightLift.IsAbsKan (RightLift.mk i ε)) :
    IsIso ε ∧ ∃ ρ : (i ≫ p₀) ≫ ofHom f ⟶ ofHom g,
      ∀ (Y : HomotopyTwoCategory D) (c : Y ⟶ of C) (b : Y ⟶ of B)
        (χ : b ≫ ofHom f ⟶ c ≫ ofHom g), ∃! l : b ⟶ c ≫ i ≫ p₀,
        rightFactor (RightLift.mk (i ≫ p₀) ρ) c b l = χ :=
  ⟨isIso K f g H.isKan, _, fun Y c b χ ↦
    ((isAbsKan_iff_bijective_rightFactor _).mp (project K f g H) Y c b).existsUnique χ⟩

theorem obstruct {i : of C ⟶ P} {ε : i ≫ p₁ ⟶ ofHom g} (h : ¬IsIso ε) :
    ¬Nonempty (RightLift.IsKan (RightLift.mk i ε)) :=
  fun ⟨H⟩ ↦ h (isIso K f g H)

theorem identity :
    ∃ (i : of C ⟶ of (comma K (𝟙 A) (𝟙 A)))
      (e : i ≫ ofHom (commaP1 K (𝟙 A) (𝟙 A)) = ofHom g),
      Nonempty (RightLift.IsAbsKan (RightLift.mk i (eqToHom e))) := by
  obtain ⟨a, _, h⟩ := named K (𝟙 A) g
    (rightOfAdjunction (Bicategory.Adjunction.id (of A)) (ofHom g))
  exact ⟨a.hom, a.fac₁, h⟩

theorem cones (J : SSet.{v}) (d : C ⟶ (K.cotensor J A).obj) :
    let δ := (K.cotensor J A).diagonal
    DiagramLimits.HasLimit K J A (ofHom d) ↔
      ∃ (i : of C ⟶ of (comma K δ (𝟙 _)))
        (ε : i ≫ ofHom (commaP1 K δ (𝟙 _)) ⟶ ofHom d),
        Nonempty (RightLift.IsAbsKan (RightLift.mk i ε)) :=
  exists_iff K (K.cotensor J A).diagonal d

end LeanFormalizations.InfinityCosmos.CommaCodomainLiftingTests
