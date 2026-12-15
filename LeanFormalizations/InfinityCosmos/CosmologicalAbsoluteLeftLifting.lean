module

public import LeanFormalizations.InfinityCosmos.CosmologicalLeftLiftingCommaMap
public import LeanFormalizations.InfinityCosmos.LeftLiftingCommaCriterion
public import Mathlib.CategoryTheory.Bicategory.Kan.Adjunction

/-!
# Cosmological functors preserve absolute left liftings

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Corollary 3.5.7, p. 86](https://math.jhu.edu/~eriehl/elements.pdf#page=100),
[the dual of Theorem 3.5.3, equation (3.5.4), p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97)
and [Definition 1.3.1 and Lemma 1.3.2](https://math.jhu.edu/~eriehl/elements.pdf#page=42).
The image of the source comparison is an equivalence after transport by the comma
isomorphisms. Reflection into the enriched slice retains this transported map as the
forward arrow. The target comma criterion then gives the absolute left lifting.

We use Mathlib's
[left lifts and their restrictions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L174-L234)
and [absolute left Kan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L144-L154)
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

The application at an adjunction unit uses Mathlib's
[absolute left Kan lift of an adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/Adjunction.lean#L132-L140)
by Yuma Mizuno (copyright (c) 2024 Yuma Mizuno) and the
[strict image of an adjunction unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L393-L396)
from the file by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).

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
variable {A B C : E} (f : B ⟶ A) (g : C ⟶ A) (ℓ : C ⟶ B)
variable (η : ofHom g ⟶ ofHom ℓ ≫ ofHom f)
variable (h : Nonempty (LeftLift.IsAbsKan (LeftLift.mk (ofHom ℓ) η)))

local notation "G" => underlyingFunctor F.enriched
local notation "H" => F.homotopyTwoFunctor
local notation "p₀" => ofHom (K.commaP0 ℓ (𝟙 B))
local notation "p₁" => ofHom (K.commaP1 ℓ (𝟙 B))
local notation "τ" => F.mapLeftLiftingCell f g ℓ η

/-- The underlying arrow of the transported slice map is the image of the given comparison
conjugated by the comma isomorphisms. -/
theorem mapLeftLiftingCommaSliceHomOfRealization_left (y : CommaMap K g f p₀ p₁) :
    (leftLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g) ((G).map ℓ)
        (F.mapLeftLiftingCommaMap f g ℓ y)).left =
      (F.leftRepresentationIso ℓ).inv ≫ (G).map y.hom ≫ (F.commaIso g f).hom :=
  (leftLiftingCommaSliceHomOfRealization_left L _ _ _ _).trans
    (F.mapLeftLiftingCommaMap_hom f g ℓ y)

include h in
/-- The transported map of any realization of (3.5.4) is the forward arrow of an
equivalence in the enriched slice over the ordered product of the image objects. -/
theorem mapLeftLiftingCommaSliceEquivalence_of_realization (y : CommaMap K g f p₀ p₁)
    (hy : commaPastedCell K g f p₀ p₁ y = leftLiftingCommaCell K f g ℓ η) :
    ∃ d : Bicategory.Equivalence (of (leftRepresentation L ((G).map ℓ)))
        (of (commaSlice L ((G).map g) ((G).map f))),
      d.hom = ofHom (leftLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g)
        ((G).map ℓ) (F.mapLeftLiftingCommaMap f g ℓ y)) := by
  obtain ⟨ε₀, ι₀, _, _, _, _⟩ := leftLiftingCommaInverse_isos_of_realization K f g ℓ η h y hy
  let e := mapEquivalence (H) (Bicategory.Equivalence.mkOfAdjointifyCounit ι₀.symm ε₀)
  let i := F.leftRepresentationIso ℓ
  let j := F.commaIso g f
  let m := leftLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g) ((G).map ℓ)
    (F.mapLeftLiftingCommaMap f g ℓ y)
  let forward : (G).obj (K.comma ℓ (𝟙 B)) ⟶ (G).obj (K.comma g f) := e.hom
  let backward : (G).obj (K.comma g f) ⟶ (G).obj (K.comma ℓ (𝟙 B)) := e.inv
  -- Conjugate the ambient inverse and cancel the comparisons in its two composites.
  let n := ofHom j.inv ≫ ofHom backward ≫ ofHom i.hom
  have hm : ofHom m.left = ofHom i.inv ≫ e.hom ≫ ofHom j.hom :=
    F.mapLeftLiftingCommaSliceHomOfRealization_left f g ℓ y
  have η : 𝟙 (of (leftRepresentation L ((G).map ℓ)).left) ≅ ofHom m.left ≫ n := calc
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
  have ε : n ≫ ofHom m.left ≅ 𝟙 (of (commaSlice L ((G).map g) ((G).map f)).left) := calc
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
theorem mapLeftLiftingCommaSliceEquivalence :
    ∃ d : Bicategory.Equivalence (of (leftRepresentation L ((G).map ℓ)))
        (of (commaSlice L ((G).map g) ((G).map f))),
      d.hom = ofHom (leftLiftingCommaSliceHomOfRealization L ((G).map f) ((G).map g)
        ((G).map ℓ) (F.mapLeftLiftingCommaMap f g ℓ (leftLiftingCommaMap K f g ℓ η))) :=
  F.mapLeftLiftingCommaSliceEquivalence_of_realization f g ℓ η h
    (leftLiftingCommaMap K f g ℓ η) (leftLiftingCommaMap_pastedCell K f g ℓ η)

include h in
/-- The left dual of Corollary 3.5.7. The target universal property holds at all test objects
of the target cosmos. -/
theorem mapLeftLifting_isAbsKan :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk (ofHom ((G).map ℓ)) (τ))) :=
  (leftLifting_isAbsKan_iff_commaSliceEquivalence_of_realization L _ _ _ (τ)
    (F.mapLeftLiftingCommaMap f g ℓ (leftLiftingCommaMap K f g ℓ η))
    (F.mapLeftLiftingCommaMap_chosen_pastedCell f g ℓ η)).2
    (F.mapLeftLiftingCommaSliceEquivalence f g ℓ η h)

section AdjunctionUnit

variable {X Y : E} {l : X ⟶ Y} {r : Y ⟶ X} (a : Bicategory.Adjunction (ofHom l) (ofHom r))

/-- At an adjunction unit, the image left lifting cell is the unit of the image adjunction
after the strict identity comparison. -/
theorem mapLeftLiftingCell_unit :
    F.mapLeftLiftingCell r (𝟙 X) l a.unit =
      eqToHom ((H).map_id (of X)) ≫ ((H).mapAdjunction a).unit := by
  rw [StrictPseudofunctor.mapAdjunction_unit']
  simp only [mapLeftLiftingCell, (H).mapComp_eq_eqToIso, eqToIso.hom, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rfl

/-- The left dual of Corollary 3.5.7 at the unit of a given adjunction. The image of the left
adjoint is an absolute left lifting of the identity along the image of the right adjoint, with
the image cell of `mapLeftLiftingCell_unit`. -/
theorem mapLeftLifting_isAbsKan_unit :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk (ofHom ((G).map l))
      (F.mapLeftLiftingCell r (𝟙 X) l a.unit))) :=
  F.mapLeftLifting_isAbsKan r (𝟙 X) l a.unit ⟨a.isAbsoluteLeftKanLift⟩

end AdjunctionUnit

end

end LeanFormalizations.CosmologicalFunctor
