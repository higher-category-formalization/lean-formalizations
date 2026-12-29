module

import RiehlVerity.InfinityCosmos.FiberedConeAdjunction

/-! # The two restrictions and the adjunctions in their actual enriched slices -/

open CategoryTheory SimplicialCategory Bicategory SSet
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.FiberedConeAdjunctionTests

open LeanFormalizations.Quasicategories HomotopyTwoCategory DiagramLimits ConeAdjunction

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) (A : C)

local notation "P" => conesOver K J A
local notation "Q" => coconesOver K J A

theorem restrictions :
    (P).toIdentity.left = (K.cotensor (simplicialJoin Δ[0] J) A).restrict
        (K.cotensor J A) (simplicialJoinInr Δ[0] J) ∧
    (Q).toIdentity.left = (K.cotensor (simplicialJoin J Δ[0]) A).restrict
        (K.cotensor J A) (simplicialJoinInl J Δ[0]) := by
  exact ⟨rfl, rfl⟩

theorem all_limits :
    (∀ (D : HomotopyTwoCategory C) (d : D ⟶ diagrams K J A), HasLimit K J A d) ↔
      ∃ r : of (Slice.identity K (K.cotensor J A).obj) ⟶ of (P), Nonempty (Bicategory.Adjunction (ofHom (P).toIdentity) r) :=
  (hasLimitsOfShape_iff K J A).symm.trans (limits_iff K J A)

theorem all_colimits :
    (∀ (D : HomotopyTwoCategory C) (d : D ⟶ diagrams K J A), HasColimit K J A d) ↔
      ∃ l : of (Slice.identity K (K.cotensor J A).obj) ⟶ of (Q), Nonempty (Bicategory.Adjunction l (ofHom (Q).toIdentity)) :=
  (hasColimitsOfShape_iff K J A).symm.trans (colimits_iff K J A)

end LeanFormalizations.InfinityCosmos.FiberedConeAdjunctionTests
