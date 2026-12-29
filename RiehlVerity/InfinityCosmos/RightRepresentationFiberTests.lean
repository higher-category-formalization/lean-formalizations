module

import RiehlVerity.InfinityCosmos.RightRepresentationFiber

/-!
# Pullback uniqueness, represented terminality and a change of parameter
-/

open CategoryTheory Limits Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.RightRepresentationFiberTests

open HomotopyTwoCategory RightRepresentationFiber

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B T X : D}
    (K : InfinityCosmos D) (f : A ⟶ B) (a : T ⟶ A)

local notation "Q" => comma K (𝟙 B) (a ≫ f)
local notation "S" => rightRepresentationOver K f
local notation "I" => Slice.identity K A

/-- Uniqueness of the lift in the ordinary pullback square. -/
theorem lift (r : I ⟶ S) (x : T ⟶ Q)
    (h : x ≫ comparison K f a = a ≫ r.left)
    (k : x ≫ commaP1 K (𝟙 B) (a ≫ f) = 𝟙 T) : x = point K f a r :=
  (isPullback K f a).hom_ext (h.trans (point_comparison K f a r).symm)
    (k.trans (point_projection K f a r).symm)

/-- At every probe the pulled-back point receives exactly one cell from each family. -/
theorem universal (hT : IsTerminal T) :
    ∃ r : I ⟶ S, ∀ (Y : D) (x : of Y ⟶ of Q),
      Nonempty (Unique (x ⟶ ofHom (hT.from Y) ≫ ofHom (point K f a r))) := by
  obtain ⟨r, _, _, _, _, _, _, ⟨b⟩⟩ := terminal_point K f a hT
  refine ⟨r, fun Y x ↦ ?_⟩
  let := terminalTwoCellUnique K hT Y (x ≫ ofHom (hT.from Q)) (ofHom (hT.from Y))
  exact ⟨b.homEquiv₂.symm.unique⟩

/-- Restrict along two successive, possibly noninvertible parameter maps. -/
theorem twice (h : X ⟶ T) :
    ∃ r : I ⟶ S,
      (h ≫ point K f a r) ≫ comparison K f a = (h ≫ a) ≫ r.left ∧
      (h ≫ point K f a r) ≫ commaP0 K (𝟙 B) (a ≫ f) = (h ≫ a) ≫ f := by
  obtain ⟨s, b, _, v, e, _⟩ := exists_rightRepresentationFiberedAdjunction K f
  let r := (S).ofSection s
  obtain ⟨_, w, _⟩ := restrict_identity K f a r b v e
  refine ⟨r, ?_, ?_⟩
  · rw [Category.assoc, point_comparison]
    exact (Category.assoc h a r.left).symm
  · rw [Category.assoc, w, Category.assoc]

end LeanFormalizations.InfinityCosmos.RightRepresentationFiberTests
