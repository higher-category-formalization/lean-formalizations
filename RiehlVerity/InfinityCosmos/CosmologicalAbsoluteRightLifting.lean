module

public import RiehlVerity.InfinityCosmos.CosmologicalRightLiftingCommaMap
public import RiehlVerity.InfinityCosmos.RightLiftingCommaCriterion

/-!
# Cosmological functors preserve absolute right liftings

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Corollary 3.5.7, p. 86](https://math.jhu.edu/~eriehl/elements.pdf#page=100),
[Theorem 3.5.3, equation (3.5.4), p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97)
and [Definition 1.3.1 and Lemma 1.3.2](https://math.jhu.edu/~eriehl/elements.pdf#page=42).
The image of the source comparison is an equivalence after transport by the comma
isomorphisms. Reflection into the enriched slice retains this transported map as the
forward arrow. The target comma criterion then gives the absolute right lifting.

We use Mathlib's
[right lifts and their restrictions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399)
and [absolute right Kan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L244-L254)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno),
[bicategorical equivalences and adjointification](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L281)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno),
and [whiskering of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L259)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
We also use
[isomorphism identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L86-L119)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn (copyright (c) 2017 Kim Morrison)
and [equality isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L219)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Bicategory SimplicialCategory
open scoped Bicategory

universe v u w

namespace LeanFormalizations.CosmologicalFunctor

open InfinityCosmos HomotopyTwoCategory

noncomputable section

variable {E : Type u} {D : Type w} [Category.{v} E] [Category.{v} D]
  [SimplicialCategory E] [SimplicialCategory D]
variable {K : InfinityCosmos E} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)
variable {A B C : E} (f : B ⟶ A) (g : C ⟶ A) (r : C ⟶ B)
variable (ρ : ofHom r ≫ ofHom f ⟶ ofHom g)
variable (h : Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom r) ρ)))

local notation "G" => underlyingFunctor F.enriched
local notation "H" => F.homotopyTwoFunctor
local notation "p₀" => ofHom (K.commaP0 (𝟙 B) r)
local notation "p₁" => ofHom (K.commaP1 (𝟙 B) r)
local notation "τ" => F.mapRightLiftingCell f g r ρ

/-- The underlying arrow of the transported slice map is the image of the given comparison
conjugated by the comma isomorphisms. -/
theorem mapRightLiftingCommaSliceHomOfRealization_left (y : CommaMap K f g p₀ p₁) :
    (rightLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g) ((G).map r)
        (F.mapRightLiftingCommaMap f g r y)).left =
      (F.rightRepresentationIso r).inv ≫ (G).map y.hom ≫ (F.commaIso f g).hom :=
  (rightLiftingCommaSliceHomOfRealization_left L _ _ _ _).trans
    (F.mapRightLiftingCommaMap_hom f g r y)

include h in
/-- The transported map of any realization of (3.5.4) is the forward arrow of an
equivalence in the enriched slice over the ordered product of the image objects. -/
theorem mapRightLiftingCommaSliceEquivalence_of_realization (y : CommaMap K f g p₀ p₁)
    (hy : commaPastedCell K f g p₀ p₁ y = rightLiftingCommaCell K f g r ρ) :
    ∃ d : Bicategory.Equivalence (of (rightRepresentation L ((G).map r)))
        (of (commaSlice L ((G).map f) ((G).map g))),
      d.hom = ofHom (rightLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g)
        ((G).map r) (F.mapRightLiftingCommaMap f g r y)) := by
  obtain ⟨ε₀, ι₀, _, _, _, _⟩ := rightLiftingCommaInverse_isos_of_realization K f g r ρ h y hy
  let e := mapEquivalence (H) (Bicategory.Equivalence.mkOfAdjointifyCounit ι₀.symm ε₀)
  let i := F.rightRepresentationIso r
  let j := F.commaIso f g
  let m := rightLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g) ((G).map r)
    (F.mapRightLiftingCommaMap f g r y)
  let forward : (G).obj (K.comma (𝟙 B) r) ⟶ (G).obj (K.comma f g) := e.hom
  let backward : (G).obj (K.comma f g) ⟶ (G).obj (K.comma (𝟙 B) r) := e.inv
  -- Conjugate the ambient inverse and cancel the comparisons in its two composites.
  let n := ofHom j.inv ≫ ofHom backward ≫ ofHom i.hom
  have hm : ofHom m.left = ofHom i.inv ≫ e.hom ≫ ofHom j.hom :=
    F.mapRightLiftingCommaSliceHomOfRealization_left f g r y
  have η : 𝟙 (of (rightRepresentation L ((G).map r)).left) ≅ ofHom m.left ≫ n := calc
    _ ≅ (ofHom i.inv ≫ 𝟙 _) ≫ ofHom i.hom := eqToIso (by
      change 𝟙 _ = (i.inv ≫ 𝟙 _) ≫ i.hom
      rw [Category.comp_id, i.inv_hom_id])
    _ ≅ (ofHom i.inv ≫ (e.hom ≫ e.inv)) ≫ ofHom i.hom :=
      (ofHom i.inv ◁ᵢ e.unit) ▷ᵢ ofHom i.hom
    _ ≅ _ := eqToIso (by
      rw [hm]
      change (i.inv ≫ (forward ≫ backward)) ≫ i.hom =
        (i.inv ≫ forward ≫ j.hom) ≫ j.inv ≫ backward ≫ i.hom
      simp only [Category.assoc, Iso.hom_inv_id_assoc])
  have ε : n ≫ ofHom m.left ≅ 𝟙 (of (commaSlice L ((G).map f) ((G).map g)).left) := calc
    n ≫ ofHom m.left ≅ (ofHom j.inv ≫ (e.inv ≫ e.hom)) ≫ ofHom j.hom := eqToIso (by
      rw [hm]
      change (j.inv ≫ backward ≫ i.hom) ≫ i.inv ≫ forward ≫ j.hom =
        (j.inv ≫ (backward ≫ forward)) ≫ j.hom
      simp only [Category.assoc, Iso.hom_inv_id_assoc])
    _ ≅ (ofHom j.inv ≫ 𝟙 _) ≫ ofHom j.hom :=
      (ofHom j.inv ◁ᵢ e.counit) ▷ᵢ ofHom j.hom
    _ ≅ _ := eqToIso (by
      change (j.inv ≫ 𝟙 _) ≫ j.hom = 𝟙 _
      rw [Category.comp_id, j.inv_hom_id])
  obtain ⟨_, d, _, _, _, hd, _, _⟩ := Slice.reflectsEquivalence m η ε
  exact ⟨d, hd⟩

include h in
/-- The image of the chosen source comparison is also the forward arrow of a slice equivalence. -/
theorem mapRightLiftingCommaSliceEquivalence :
    ∃ d : Bicategory.Equivalence (of (rightRepresentation L ((G).map r)))
        (of (commaSlice L ((G).map f) ((G).map g))),
      d.hom = ofHom (rightLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g)
        ((G).map r) (F.mapRightLiftingCommaMap f g r (rightLiftingCommaMap K f g r ρ))) :=
  F.mapRightLiftingCommaSliceEquivalence_of_realization f g r ρ h
    (rightLiftingCommaMap K f g r ρ) (rightLiftingCommaMap_pastedCell K f g r ρ)

include h in
/-- Corollary 3.5.7 for right liftings. The target universal property holds at all test objects
of the target cosmos. -/
theorem mapRightLifting_isAbsKan :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom ((G).map r)) (τ))) :=
  (rightLifting_isAbsKan_iff_commaSliceEquivalence_of_realization L _ _ _ (τ)
    (F.mapRightLiftingCommaMap f g r (rightLiftingCommaMap K f g r ρ))
    (F.mapRightLiftingCommaMap_chosen_pastedCell f g r ρ)).2
    (F.mapRightLiftingCommaSliceEquivalence f g r ρ h)

end

end LeanFormalizations.CosmologicalFunctor
