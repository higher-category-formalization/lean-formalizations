module

import RiehlVerity.InfinityCosmos.SpanGluing
import RiehlVerity.InfinityCosmos.CommaMap

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.SpanGluingTests

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) {A B X Y : C}

local notation "I" => K.cotensor Δ[1] A
local notation "J" => K.cotensor Δ[1] B

variable (f g : X ⟶ (K.cotensor Δ[1] A).obj)

section

local notation "H" => K.cotensor Λ[2, 0] A
local notation "G" => K.cotensor Λ[2, 0] B
local notation "u₁" => SimplicialCotensor.restrict (H) (I) horn₂₀.ι₀₁
local notation "v₁" => SimplicialCotensor.restrict (H) (I) horn₂₀.ι₀₂

variable (w :
    f ≫ (K.cotensor Δ[1] A).intervalEndpoint 0 = g ≫ (K.cotensor Δ[1] A).intervalEndpoint 0)

include w in
theorem span_unique :
    ∃! d : X ⟶ (H).obj, d ≫ u₁ = f ∧ d ≫ v₁ = g := by
  let h := SpanGluing.span K A
  exact ⟨h.lift f g w, ⟨h.lift_fst f g w, h.lift_snd f g w⟩,
    fun _ e ↦ h.hom_ext (e.1.trans (h.lift_fst f g w).symm)
      (e.2.trans (h.lift_snd f g w).symm)⟩

theorem span_map (a : Y ⟶ X) (b : A ⟶ B) :
    a ≫ (SpanGluing.span K A).lift f g w ≫ (H).postcompose (G) b =
      (SpanGluing.span K B).lift (a ≫ f ≫ (I).postcompose (J) b)
        (a ≫ g ≫ (I).postcompose (J) b) (by
          simp only [Category.assoc, intervalEndpoint_postcompose]
          rw [← Category.assoc f, w, Category.assoc g]) := by
  apply (SpanGluing.span K B).hom_ext
  · rw [Category.assoc, Category.assoc, ← SimplicialCotensor.restrict_postcompose,
      ← Category.assoc ((SpanGluing.span K A).lift _ _ _), IsPullback.lift_fst,
      IsPullback.lift_fst]
  · rw [Category.assoc, Category.assoc, ← SimplicialCotensor.restrict_postcompose,
      ← Category.assoc ((SpanGluing.span K A).lift _ _ _), IsPullback.lift_snd,
      IsPullback.lift_snd]

end

section

local notation "H" => K.cotensor Λ[2, 2] A
local notation "G" => K.cotensor Λ[2, 2] B
local notation "u₁" => SimplicialCotensor.restrict (H) (I) horn₂₂.ι₀₂
local notation "v₁" => SimplicialCotensor.restrict (H) (I) horn₂₂.ι₁₂

variable (w :
    f ≫ (K.cotensor Δ[1] A).intervalEndpoint 1 = g ≫ (K.cotensor Δ[1] A).intervalEndpoint 1)

include w in
theorem cospan_unique :
    ∃! d : X ⟶ (H).obj, d ≫ u₁ = f ∧ d ≫ v₁ = g := by
  let h := SpanGluing.cospan K A
  exact ⟨h.lift f g w, ⟨h.lift_fst f g w, h.lift_snd f g w⟩,
    fun _ e ↦ h.hom_ext (e.1.trans (h.lift_fst f g w).symm)
      (e.2.trans (h.lift_snd f g w).symm)⟩

theorem cospan_map (a : Y ⟶ X) (b : A ⟶ B) :
    a ≫ (SpanGluing.cospan K A).lift f g w ≫ (H).postcompose (G) b =
      (SpanGluing.cospan K B).lift (a ≫ f ≫ (I).postcompose (J) b)
        (a ≫ g ≫ (I).postcompose (J) b) (by
          simp only [Category.assoc, intervalEndpoint_postcompose]
          rw [← Category.assoc f, w, Category.assoc g]) := by
  apply (SpanGluing.cospan K B).hom_ext
  · rw [Category.assoc, Category.assoc, ← SimplicialCotensor.restrict_postcompose,
      ← Category.assoc ((SpanGluing.cospan K A).lift _ _ _), IsPullback.lift_fst,
      IsPullback.lift_fst]
  · rw [Category.assoc, Category.assoc, ← SimplicialCotensor.restrict_postcompose,
      ← Category.assoc ((SpanGluing.cospan K A).lift _ _ _), IsPullback.lift_snd,
      IsPullback.lift_snd]

end

end
end LeanFormalizations.InfinityCosmos.SpanGluingTests
