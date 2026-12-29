module

import RiehlVerity.InfinityCosmos.CommaRightSection
import RiehlVerity.InfinityCosmos.ConeRepresentability

/-!
# Applications of the section criterion to identities, adjunctions and limits
-/

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaRightSectionTests

open HomotopyTwoCategory CommaRightSection AbsoluteLiftingAdjunction

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C : D}
    (K : InfinityCosmos D)

theorem identity (r : C ⟶ B) :
    ∃ (i : of C ⟶ of (comma K (𝟙 B) r)) (a : ofHom (commaP1 K (𝟙 B) r) ⊣ i),
      IsIso a.counit ∧ i ≫ ofHom (commaP0 K (𝟙 B) r) = ofHom r :=
  of_representation K _ _ r (commaRightRepresentedBy_self K r)

theorem terminal (r : C ⟶ B) : (commaOver K (𝟙 B) r).HasFiberedTerminal :=
  (representable_iff_fiberedTerminal K _ _).mp ⟨r, commaRightRepresentedBy_self K r⟩

theorem adjoint (f : B ⟶ A) {i : of A ⟶ of (comma K f (𝟙 A))}
    (a : ofHom (commaP1 K f (𝟙 A)) ⊣ i) [IsIso a.counit] :
    ∃ b : ofHom f ⊣ (i ≫ ofHom (commaP0 K f (𝟙 A))),
      b.counit = cell (q := ofHom (commaP0 K f (𝟙 A))) (p := ofHom (commaP1 K f (𝟙 A)))
        (f := ofHom f) (g := ofHom (𝟙 A)) (commaCell K f (𝟙 A)) a := by
  obtain ⟨h⟩ := absolute K f (𝟙 A) a
  exact ⟨adjunctionOfAbsoluteRightLift _ h, adjunctionOfAbsoluteRightLift_counit _ h⟩

variable (J : SSet.{v}) (d : C ⟶ (K.cotensor J A).obj)

theorem family :
    DiagramLimits.HasLimit K J A (ofHom d) ↔
      (commaOver K (K.cotensor J A).diagonal d).HasFiberedTerminal :=
  (DiagramLimits.hasLimit_iff_rightRepresentable K J A d).trans
    (representable_iff_fiberedTerminal K (K.cotensor J A).diagonal d)

theorem chosen {r : of (Slice.identity K C) ⟶ of (commaOver K (K.cotensor J A).diagonal d)}
    (b : ofHom (commaOver K (K.cotensor J A).diagonal d).toIdentity ⊣ r) :
    ∃ ρ, DiagramLimits.IsLimit K J A (ofHom d)
      (ofHom (show Slice.identity K C ⟶ commaOver K (K.cotensor J A).diagonal d from r).left ≫
        ofHom (commaP0 K (K.cotensor J A).diagonal d)) ρ ∧
      Arrow.mk ρ = Arrow.mk
        (ofHom (show Slice.identity K C ⟶ commaOver K (K.cotensor J A).diagonal d from r).left ◁
          commaCell K (K.cotensor J A).diagonal d) := by
  obtain ⟨ρ, e, h⟩ := strict_absolute K (K.cotensor J A).diagonal d (ofFibered K (K.cotensor J A).diagonal d b)
  exact ⟨ρ, h, e⟩

end LeanFormalizations.InfinityCosmos.CommaRightSectionTests
