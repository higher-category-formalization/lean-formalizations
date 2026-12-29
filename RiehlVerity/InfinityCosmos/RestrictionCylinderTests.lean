module

import RiehlVerity.InfinityCosmos.RestrictionCylinder

/-! # Restriction, cylinder evaluation and absolute lifts at arbitrary parameters -/

open CategoryTheory SimplicialCategory Bicategory SSet Limits
open scoped Simplicial MonoidalCategory
universe v u

namespace LeanFormalizations.InfinityCosmos.RestrictionCylinderTests
open HomotopyTwoCategory RestrictionCylinder SimplicialCotensor

variable {U V : SSet.{v}} (f : U ⟶ V)
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    (A : D) {X : D}
local notation "T" => K.cotensor U A
local notation "L" => K.cotensor V A
local notation "J" => K.cotensor (U ⊗ Δ[1]) A
local notation "I" => K.cotensor Δ[1] (SimplicialCotensor.obj T)
local notation "W" => K.cotensor (shape f) A
local notation "F" => restrict (L) (T) f
local notation "B" => restrict (W) (L) (base f)
local notation "Z" => restrict (W) (T) (tip f)
local notation "H" => restrict (W) (J) (prism f)

theorem glue (x : X ⟶ (J).obj) (y : X ⟶ (T).obj) (z : X ⟶ (L).obj)
    (s : x ≫ (J).restrict (T) SSet.ι₀ = z ≫ F)
    (t : x ≫ (J).restrict (T) SSet.ι₁ = y) :
    ∃ i : X ⟶ (W).obj, i ≫ H = x ∧ i ≫ Z = y ∧ i ≫ B = z := by
  let := SimplicialBinaryProduct.hasBinaryProducts K
  have h := square f K A
  have e : x ≫ prod.lift ((J).restrict (T) SSet.ι₁) ((J).restrict (T) SSet.ι₀) =
      prod.lift y z ≫ prod.map (𝟙 _) F := by
    apply prod.hom_ext <;> simp [s, t]
  refine ⟨h.lift x _ e, h.lift_fst _ _ _, ?_, ?_⟩
  · simpa using congrArg (· ≫ prod.fst) (h.lift_snd _ _ e)
  · simpa using congrArg (· ≫ prod.snd) (h.lift_snd _ _ e)

theorem encode (d : X ⟶ (T).obj) (r : of X ⟶ of (L).obj) (ρ : r ≫ ofHom F ⟶ ofHom d)
    (u : RightLift.IsAbsKan (RightLift.mk r ρ)) :
    ∃ (i : of X ⟶ of (W).obj) (a : i ≫ ofHom B = r) (b : i ≫ ofHom Z = ofHom d),
      cell f K A i a b = ρ ∧
      (J).homEquiv X (i ≫ H) = FatJoinCones.cylinder T (Iso.refl U)
        ((I).homEquiv X ((read f K A i a b).hom ≫ commaToInterval K F (𝟙 _))) ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk i (eqToHom b))) := by
  obtain ⟨i, a, b, e, h⟩ := named f K A d u
  exact ⟨i, a, b, e, read_prism f K A i, h⟩

theorem recover (i : of X ⟶ of (W).obj)
    (h : ∀ (Y : HomotopyTwoCategory D) (u : Y ⟶ of X) (k : Y ⟶ of (W).obj),
      Function.Bijective (fun β : k ⟶ u ≫ i ↦ β ▷ ofHom Z)) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (i ≫ ofHom B) (cell f K A i rfl rfl))) := by
  obtain ⟨l⟩ := (TransposePullback.identityLift_iff (ofHom Z) i).mpr h
  exact project f K A _ i rfl l

end LeanFormalizations.InfinityCosmos.RestrictionCylinderTests
