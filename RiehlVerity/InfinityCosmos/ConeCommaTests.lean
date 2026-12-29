module

import RiehlVerity.InfinityCosmos.ConeComma

/-! # The two product base changes in Elements 4.2.8 -/

open CategoryTheory Limits Bicategory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.ConeCommaTests
open LeanFormalizations.Quasicategories HomotopyTwoCategory FatConeComparison ConeComma

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) (A : C) {D : C} (d : D ⟶ (K.cotensor J A).obj)

local notation "T" => K.cotensor J A
local notation "L" => K.cotensor (simplicialJoin Δ[0] J) A
local notation "R" => K.cotensor (simplicialJoin J Δ[0]) A
local notation "resL" => SimplicialCotensor.restrict L T (simplicialJoinInr Δ[0] J)
local notation "resR" => SimplicialCotensor.restrict R T (simplicialJoinInl J Δ[0])
local notation "top" => SimplicialCotensor.restrict L (SimplicialCotensor.unit A) (coneVertex J)
local notation "bot" => SimplicialCotensor.restrict R (SimplicialCotensor.unit A) (coconeVertex J)
local notation "diag" => SimplicialCotensor.diagonal T

theorem over :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    (∃ φ : ofHom (top ≫ diag) ⟶ ofHom (resL ≫ 𝟙 _),
      IsWeakCommaCone (d₀ := top) (d₁ := resL) (f := diag) (g := 𝟙 _) φ) ∧
    ∃ (s : K.Slice (D ⨯ A)) (m : s.left ⟶ (L).obj),
      IsPullback m s.projection (prod.lift resL top) (prod.map d (𝟙 A)) ∧
      Nonempty (Bicategory.Equivalence (of s)
        (of (Slice.mk _ (isofibration_commaProjection K diag d)))) := by
  intro inst
  obtain ⟨_, _, φ, _, h, all⟩ := cone K J A
  obtain ⟨s, m, sq, e, _⟩ := all diag d d (𝟙 A) rfl (by simp)
  exact ⟨⟨φ, h⟩, s, m, sq, ⟨e⟩⟩

theorem under :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    (∃ φ : ofHom (resR ≫ 𝟙 _) ⟶ ofHom (bot ≫ diag),
      IsWeakCommaCone (d₀ := resR) (d₁ := bot) (f := 𝟙 _) (g := diag) φ) ∧
    ∃ (s : K.Slice (A ⨯ D)) (m : s.left ⟶ (R).obj),
      IsPullback m s.projection (prod.lift bot resR) (prod.map (𝟙 A) d) ∧
      Nonempty (Bicategory.Equivalence (of s)
        (of (Slice.mk _ (isofibration_commaProjection K d diag)))) := by
  intro inst
  obtain ⟨_, _, φ, _, h, all⟩ := cocone K J A
  obtain ⟨s, m, sq, e, _⟩ := all d diag (𝟙 A) d (by simp) rfl
  exact ⟨⟨φ, h⟩, s, m, sq, ⟨e⟩⟩

end LeanFormalizations.InfinityCosmos.ConeCommaTests
