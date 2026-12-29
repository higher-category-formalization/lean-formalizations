module

import RiehlVerity.InfinityCosmos.ConeAdjunction

/-! # Both equations on one equivalence, with the original cone and cocone shapes -/

open CategoryTheory Bicategory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.ConeAdjunctionTests
open LeanFormalizations.Quasicategories HomotopyTwoCategory DiagramLimits ConeAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (J : SSet.{v}) (A : C)

theorem cone :
    ∃ u : Bicategory.Equivalence (diagrams K (simplicialJoin Δ[0] J) A)
        (of (comma K (K.cotensor J A).diagonal (𝟙 _))),
      u.hom ≫ ofHom (commaP1 K (K.cotensor J A).diagonal (𝟙 _)) =
        restriction K A (simplicialJoinInr Δ[0] J) ∧
      u.hom ≫ ofHom (commaP0 K (K.cotensor J A).diagonal (𝟙 _)) =
        ofHom ((K.cotensor (simplicialJoin Δ[0] J) A).restrict (SimplicialCotensor.unit A)
          (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{v}) ≫ simplicialJoinInl Δ[0] J)) := by
  obtain ⟨u, h, k⟩ := coneEndpoints K A (Iso.refl (simplicialJoin Δ[0] J))
  rw [Iso.refl_hom, Category.comp_id] at h k
  exact ⟨u, h, k⟩

theorem cocone :
    ∃ u : Bicategory.Equivalence (diagrams K (simplicialJoin J Δ[0]) A)
        (of (comma K (𝟙 _) (K.cotensor J A).diagonal)),
      u.hom ≫ ofHom (commaP0 K (𝟙 _) (K.cotensor J A).diagonal) =
        restriction K A (simplicialJoinInl J Δ[0]) ∧
      u.hom ≫ ofHom (commaP1 K (𝟙 _) (K.cotensor J A).diagonal) =
        ofHom ((K.cotensor (simplicialJoin J Δ[0]) A).restrict (SimplicialCotensor.unit A)
          (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{v}) ≫ simplicialJoinInr J Δ[0])) := by
  obtain ⟨u, h, k⟩ := coconeEndpoints K A (Iso.refl (simplicialJoin J Δ[0]))
  rw [Iso.refl_hom, Category.comp_id] at h k
  exact ⟨u, h, k⟩

end LeanFormalizations.InfinityCosmos.ConeAdjunctionTests
