module

import RiehlVerity.InfinityCosmos.TowerWeakUniversalProperty

/-!
# Consumers for tower limits

The map induced by a map of towers has the prescribed projections uniquely.
A compatible family of invertible 2-cells lifts to an isomorphism.
-/

open CategoryTheory Limits Opposite SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.TowerWeakUniversalPropertyTests

open HomotopyTwoCategory TowerWeakUniversalProperty

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) {F : ℕᵒᵖ ⥤ C}
    (h : ∀ n, K.isofibrations (F.map (homOfLE (Nat.le_succ n)).op))
    {c : Cone F} (hc : IsLimit c) {X : C}

local notation "p" n:max => F.map (Quiver.Hom.op (homOfLE (Nat.le_succ n)))
local notation "q" n:max => c.π.app (op n)

include hc in
theorem induced {D : ℕᵒᵖ ⥤ C} (d : Cone D) (α : D ⟶ F) :
    ∃! x : of d.pt ⟶ of c.pt, ∀ n : ℕ,
      x ≫ ofHom (q n) = ofHom (d.π.app (op n) ≫ α.app (op n)) := by
  apply oneCellInduction hc (fun n ↦ ofHom (d.π.app (op n) ≫ α.app (op n)))
  intro n
  exact ((Cone.postcompose α).obj d).w (homOfLE (Nat.le_succ n)).op

include hc h in
theorem liftIso {x y : of X ⟶ of c.pt}
    (a : ∀ n : ℕ, x ≫ ofHom (q n) ≅ y ≫ ofHom (q n))
    (w : ∀ n, Arrow.mk ((a (n + 1)).hom ▷ ofHom (p n)) = Arrow.mk (a n).hom) :
    ∃ e : x ≅ y, ∀ n : ℕ, e.hom ▷ ofHom (q n) = (a n).hom := by
  obtain ⟨τ, hτ⟩ := twoCellInduction K h hc (fun n ↦ (a n).hom) w
  have : IsIso τ := twoCellConservativity K h hc τ (fun n ↦ by rw [hτ n]; infer_instance)
  exact ⟨asIso τ, hτ⟩

end LeanFormalizations.InfinityCosmos.TowerWeakUniversalPropertyTests
