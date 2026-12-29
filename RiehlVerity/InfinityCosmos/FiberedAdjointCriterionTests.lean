module

import RiehlVerity.InfinityCosmos.FiberedAdjointCriterion

/-! Recover the given sections directly and test both directions at the identity. -/

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.FiberedAdjointCriterionTests

open HomotopyTwoCategory FiberedAdjointCriterion

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {A B : D} (f : B ⟶ A)

local notation "R" => CommaRightSection.commaOver K f (𝟙 A)
local notation "L" => CommaLeftSection.commaOver K f (𝟙 A)

theorem terminal (s : Slice.identity K A ⟶ R)
    (t : Bicategory.Adjunction (ofHom (R).toIdentity) (ofHom s)) :
    s.left ≫ commaP1 K f (𝟙 A) = 𝟙 A ∧
    ∃ a : Bicategory.Adjunction (ofHom f) (ofHom (s.left ≫ commaP0 K f (𝟙 A))),
      Arrow.mk a.counit = Arrow.mk (ofHom s.left ◁ commaCell K f (𝟙 A)) :=
  ⟨(R).isSection (ofHom s), fromTerminal K f t⟩

theorem initial (s : Slice.identity K A ⟶ L)
    (t : Bicategory.Adjunction (ofHom s) (ofHom (L).toIdentity)) :
    s.left ≫ commaP0 K (𝟙 A) f = 𝟙 A ∧
    ∃ a : Bicategory.Adjunction (ofHom (s.left ≫ commaP1 K (𝟙 A) f)) (ofHom f),
      Arrow.mk a.unit = Arrow.mk (ofHom s.left ◁ commaCell K (𝟙 A) f) :=
  ⟨(L).isSection (ofHom s), fromInitial K f t⟩

theorem identity (A : D) :
    (CommaRightSection.commaOver K (𝟙 A) (𝟙 A)).HasFiberedTerminal ∧
    (CommaLeftSection.commaOver K (𝟙 A) (𝟙 A)).HasFiberedInitial :=
  ⟨(right_iff K (𝟙 A)).mp ⟨𝟙 A, ⟨Bicategory.Adjunction.id (of A)⟩⟩,
    (left_iff K (𝟙 A)).mp ⟨𝟙 A, ⟨Bicategory.Adjunction.id (of A)⟩⟩⟩

theorem both (r : (R).HasFiberedTerminal) (l : (L).HasFiberedInitial) :
    ∃ (u v : A ⟶ B), Nonempty (Bicategory.Adjunction (ofHom u) (ofHom f)) ∧
      Nonempty (Bicategory.Adjunction (ofHom f) (ofHom v)) := by
  obtain ⟨u, hu⟩ := (left_iff K f).mpr l
  obtain ⟨v, hv⟩ := (right_iff K f).mpr r
  exact ⟨u, v, hu, hv⟩

end LeanFormalizations.InfinityCosmos.FiberedAdjointCriterionTests
