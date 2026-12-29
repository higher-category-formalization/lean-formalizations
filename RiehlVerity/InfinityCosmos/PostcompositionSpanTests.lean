module

import RiehlVerity.InfinityCosmos.PostcompositionSpan

/-!
# Testing the section criterion

On a single span, test the equality to the prescribed pasting on every
realization, and recover an actual section with the chosen composite.
-/

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.PostcompositionSpanTests

open HomotopyTwoCategory PostcompositionSpan

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {X A : C} (b a : X ⟶ A) (α : ofHom b ⟶ ofHom a)

local notation "Rb" => rightRepresentation K b
local notation "Ra" => rightRepresentation K a
local notation "q₀" => ofHom (commaP0 K (𝟙 A) b)
local notation "q₁" => ofHom (commaP1 K (𝟙 A) b)
local notation "Maps" => CommaMap K (𝟙 A) a q₀ q₁
local notation "M" r:max => rightLiftingCommaSliceHomOfRealization K (𝟙 A) a b r

theorem allRealizations (r : Maps) (hr : RepresentationMaps.right K b a α = Quotient.mk _ r) :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    ∃ (P : K.Slice (X ⨯ A)) (l : P ⟶ Rb) (t : P ⟶ Ra), ∀ y : Maps,
      (∃ s : Rb ⟶ P, s ≫ l = 𝟙 _ ∧ s ≫ t = M y) ↔
        commaPastedCell K (𝟙 A) a q₀ q₁ y = commaCell K (𝟙 A) b ≫ q₁ ◁ α := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨P, l, t, _, _, hw, _⟩ := span K b a α r hr
  refine ⟨P, l, t, fun y ↦ (hw (M y)).trans ((fibered K b a r y).trans ?_)⟩
  rw [commaFiberedIso_iff_commaPastedCell_eq, (RepresentationMaps.right_pasting K b a α r).mp hr]
  exact eq_comm

variable (f : X ⟶ (K.cotensor Δ[1] A).obj)
local notation "src" => f ≫ SimplicialCotensor.intervalEndpoint (K.cotensor Δ[1] A) 0
local notation "tgt" => f ≫ SimplicialCotensor.intervalEndpoint (K.cotensor Δ[1] A) 1
local notation "cell" => ofHom f ◁ K.genericArrow A

theorem actualSection (h : IsIso (cell)) :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    ∃ (P : K.Slice (X ⨯ A)) (l : P ⟶ rightRepresentation K src)
      (t : P ⟶ rightRepresentation K tgt) (s : rightRepresentation K src ⟶ P),
      s ≫ l = 𝟙 _ ∧ IsRepresentableEquivalence l.left ∧ IsRepresentableEquivalence t.left ∧
      ∃ r, RepresentationMaps.right K src tgt (cell) = Quotient.mk _ r ∧
        s ≫ t = rightLiftingCommaSliceHomOfRealization K (𝟙 A) tgt src r := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨r, P, l, t, hr, hl, _, hw, ht⟩ := family K f
  obtain ⟨s, h₁, h₂⟩ := (hw _).mpr ⟨Iso.refl _⟩
  exact ⟨P, l, t, s, h₁, hl.2, (ht.mp h).2, r,
    (RepresentationMaps.right_pasting K src tgt (cell) r).mpr hr, h₂⟩

end LeanFormalizations.InfinityCosmos.PostcompositionSpanTests
