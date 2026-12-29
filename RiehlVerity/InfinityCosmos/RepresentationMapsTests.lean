module

import RiehlVerity.InfinityCosmos.RepresentationMaps
import all RiehlVerity.InfinityCosmos.TwoMatesTests

/-!
# Test the actual comparison maps and a noninvertible cell with invertible mates
-/

open CategoryTheory Bicategory SimplicialCategory

universe u v

namespace LeanFormalizations.InfinityCosmos.RepresentationMapsTests

open HomotopyTwoCategory RepresentationMaps

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B : D}
    (K : InfinityCosmos D) (f g : A ⟶ B) (α : ofHom f ⟶ ofHom g)

local notation "r" => rightLiftingCommaMap K (𝟙 B) g f (Iso.hom (ρ_ (ofHom f)) ≫ α)
local notation "l" => leftLiftingCommaMap K (𝟙 B) f g (α ≫ Iso.inv (ρ_ (ofHom g)))

theorem representatives :
    right K f g α = Quotient.mk _ r ∧ left K f g α = Quotient.mk _ l :=
  ⟨rightCommaClassification_apply K (𝟙 B) g f ((ρ_ (ofHom f)).hom ≫ α),
    leftCommaClassification_apply K (𝟙 B) f g (α ≫ (ρ_ (ofHom g)).inv)⟩

theorem compare :
    (∃ e : Bicategory.Equivalence (of (rightRepresentation K f)) (of (rightRepresentation K g)),
      e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K (𝟙 B) g f r)) ↔
    (∃ e : Bicategory.Equivalence (of (leftRepresentation K g)) (of (leftRepresentation K f)),
      e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K (𝟙 B) f g l)) :=
  (isIso_iff_right K f g α r (representatives K f g α).1).symm.trans
    (isIso_iff_left K f g α l (representatives K f g α).2)

theorem identity (j : CommaMap K (𝟙 B) f (ofHom (commaP0 K (𝟙 B) f))
    (ofHom (commaP1 K (𝟙 B) f)))
    (h : commaPastedCell K (𝟙 B) f _ _ j = commaCell K (𝟙 B) f) :
    ∃ e : Bicategory.Equivalence (of (rightRepresentation K f)) (of (rightRepresentation K f)),
      e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K (𝟙 B) f f j) := by
  have hj := (right_pasting K f f (𝟙 _) j).mpr (by
    erw [whiskerLeft_id]
    exact h.trans (Category.comp_id _).symm)
  exact (isIso_iff_right K f f (𝟙 _) j hj).mp (by infer_instance)

open LeanFormalizations.TwoMatesTests in
theorem noninvertible :
    ¬ Nonempty (RightLift.IsAbsKan (RightLift.mk (p ≫ e 0) ((ρ_ (p ≫ e 0)).hom ≫ square))) ∧
    ¬ Nonempty (LeftLift.IsAbsKan (LeftLift.mk (p ≫ e 1) (square ≫ (ρ_ (p ≫ e 1)).inv))) :=
  ⟨mt (right_iff square).mp notIso, mt (left_iff square).mp notIso⟩

end LeanFormalizations.InfinityCosmos.RepresentationMapsTests
