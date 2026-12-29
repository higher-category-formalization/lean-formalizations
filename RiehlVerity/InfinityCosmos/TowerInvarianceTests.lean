module

import RiehlVerity.InfinityCosmos.TowerInvariance

/-!
# Consumers of tower invariance

Mathlib [chosen limits and their map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/HasLimits.lean#L217-L255)
by Reid Barton, Mario Carneiro, Kim Morrison and Floris van Doorn
(copyright 2018 Kim Morrison, Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`).
-/

open CategoryTheory Limits SimplicialCategory Opposite

universe v u

namespace LeanFormalizations.InfinityCosmos.TowerInvarianceTests

open HomotopyTwoCategory TowerInvariance

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) {F G : ℕᵒᵖ ⥤ C} (α : F ⟶ G)
    (hF : ∀ n, K.isofibrations (F.map (homOfLE (Nat.le_succ n)).op))
    (hG : ∀ n, K.isofibrations (G.map (homOfLE (Nat.le_succ n)).op))
    (ha : ∀ n : ℕ, IsRepresentableEquivalence (α.app (op n)))

include hF hG ha

theorem chosen [HasLimit F] [HasLimit G] : IsRepresentableEquivalence (limMap α) :=
  isRepresentableEquivalence_map K α hF hG ha (limit.isLimit F) (limit.isLimit G)

theorem postcomp {c : Cone F} {d : Cone G} (hc : IsLimit c) (hd : IsLimit d)
    (m : c.pt ⟶ d.pt)
    (w : ∀ n : ℕ, m ≫ d.π.app (op n) = c.π.app (op n) ≫ α.app (op n)) (X : C) :
    (Bicategory.postcomp (of X) (ofHom m)).IsEquivalence := by
  have hm : m = hd.map c α :=
    hd.hom_ext (fun j ↦ (w j.unop).trans (hd.map_π c α j).symm)
  rw [hm]
  exact isEquivalence_postcomp K (isRepresentableEquivalence_map K α hF hG ha hc hd) X

end LeanFormalizations.InfinityCosmos.TowerInvarianceTests
