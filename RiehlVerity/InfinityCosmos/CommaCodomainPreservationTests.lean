module

import RiehlVerity.InfinityCosmos.CommaCodomainPreservation
import RiehlVerity.InfinityCosmos.AdjunctionPreservesLimits
import all RiehlVerity.InfinityCosmos.EligibleAdjunctionRepresentativesTests

/-! Preservation for a family of cones and failure on the walking arrow. -/

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaCodomainPreservationTests

open HomotopyTwoCategory CommaCodomainLifting DiagramLimits SimplicialCotensor
open AbsoluteLiftingAdjunction

section Cones

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C : D}
  (K : InfinityCosmos D) (S : SSet.{v}) (u : A ⟶ B)

local notation "X" => SimplicialCotensor.obj (K.cotensor S A)
local notation "Y" => SimplicialCotensor.obj (K.cotensor S B)
local notation "δ" => SimplicialCotensor.diagonal (K.cotensor S A)
local notation "δ'" => SimplicialCotensor.diagonal (K.cotensor S B)
private noncomputable abbrev act : X ⟶ Y := (action (K.cotensor S)).map (ofHom u)
local notation "U" => act K S u
local notation "m" => commaMapStrict K δ (𝟙 X) δ' (𝟙 Y) U U u (by simp)
  (diagonal_map (K.cotensor S) (ofHom u))
local notation "j" => CommaMap.hom m

theorem cones (d : C ⟶ X) {s : of C ⟶ of A} {ρ : s ≫ constant K S A ⟶ ofHom d}
    (H : IsLimit K S A (ofHom d) s ρ) :
    ∃ z : CommaMap K δ (𝟙 X) s (ofHom d),
      commaPastedCell K δ (𝟙 X) s (ofHom d) z = ρ ≫ (ρ_ (ofHom d)).inv ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk z.hom (eqToHom z.fac₁))) ∧
      (IsLimit K S B (ofHom (d ≫ U)) (s ≫ ofHom u) (mapCone K S (ofHom u) ρ) ↔
        Nonempty (RightLift.IsAbsKan (RightLift.mk (z.hom ≫ j)
          ((α_ z.hom j (ofHom (commaP1 K δ' (𝟙 Y)))).hom ≫ z.hom ◁ eqToHom (m).fac₁ ≫
            (α_ z.hom (ofHom (commaP1 K δ (𝟙 X))) (ofHom U)).inv ≫
              eqToHom z.fac₁ ▷ ofHom U)))) := by
  obtain ⟨H⟩ := H
  obtain ⟨z, w, ⟨L⟩⟩ := named K δ d H
  refine ⟨z, w, ⟨L⟩, ?_⟩
  erw [mapCone_eq K S (ofHom u) ρ]
  exact preserves_named_iff K δ d δ' U u (diagonal_map (K.cotensor S) (ofHom u)) z w L

end Cones

open EligibleAdjunctionRepresentativesTests

private noncomputable abbrev L := quasicategoryInfinityCosmos.{0}
private noncomputable abbrev t : interval ⟶ point := p
private noncomputable abbrev k : point ⟶ interval := pick x
private theorem e : 𝟙 point ≫ 𝟙 point = k ≫ t :=
  (Category.id_comp _).trans (EligibleAdjunctionRepresentativesTests.unique (pick x ≫ p)).symm

local notation "m" => commaMapStrict L (𝟙 point) (𝟙 point) t (𝟙 point)
  (𝟙 point) (𝟙 point) k rfl e
local notation "j" => CommaMap.hom m
local notation "src" => ofHom (commaP1 L (𝟙 point) (𝟙 point))
local notation "tgt" => ofHom (commaP1 L t (𝟙 point))

/-- The square taking the point to 0 in [1] fails to preserve the identity
lift even on passage to the induced square of comma objects. -/
theorem fails :
    ∃ (z : of point ⟶ of (comma L (𝟙 point) (𝟙 point))) (ε : z ≫ src ⟶ 𝟙 (of point)),
      Nonempty (RightLift.IsAbsKan (RightLift.mk z ε)) ∧
      ¬Nonempty (RightLift.IsAbsKan (RightLift.mk (z ≫ j)
        ((α_ z j tgt).hom ≫ z ◁ eqToHom (m).fac₁ ≫ (α_ z src (𝟙 (of point))).inv ≫
          ε ▷ (𝟙 (of point))))) := by
  obtain ⟨z, w, ⟨H⟩⟩ := named L (𝟙 point) (𝟙 point)
    (isAbsoluteRightKanLift (Bicategory.Adjunction.id (of point)))
  refine ⟨z.hom, eqToHom z.fac₁, ⟨H⟩, fun h ↦ ?_⟩
  obtain ⟨R⟩ := (preserves_named_iff L (𝟙 point) (𝟙 point) t (𝟙 point) k e z w H).mpr h
  have a := adjunctionOfAbsoluteRightLift (f := p) (r := 𝟙 (of point) ≫ ofHom k)
    (A := of point) _ R
  rw [Category.id_comp] at a
  exact noAdjunction ⟨a⟩

end LeanFormalizations.InfinityCosmos.CommaCodomainPreservationTests
