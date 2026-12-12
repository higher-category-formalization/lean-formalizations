module

public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingComposition
public import LeanFormalizations.InfinityCosmos.DiagramLimits

/-!
# Right adjoints preserve limits and left adjoints preserve colimits

Riehl–Verity, *Elements of ∞-Category Theory*, Theorem 2.4.2 and
diagram (2.4.3) for simplicial set shapes. Start with a single
universal cone or cocone on an arbitrary family. Paste its image with
the restricted cotensored adjunction. Interchange and the diagonal
comparison identify this paste with the original universal diagram
pasted with the restricted original adjunction. Cancellation proves
universality of the specified image cell.

The pasting calculations use Mathlib's
[whiskering and interchange laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116)
and [reassociation of right whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L344-L346)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strict bicategory structure and transport laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[transport of morphisms by equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L101-L132)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos

noncomputable section

namespace AbsoluteLifting

variable {M : Type u} [Bicategory.{w, v} M] {A B D X Y : M}

private theorem right_congr {f g : B ⟶ X} {d : D ⟶ X} {s : D ⟶ B}
    (e : f = g) {ρ : s ≫ f ⟶ d} {σ : s ≫ g ⟶ d} (h : HEq ρ σ) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ)) ↔
      Nonempty (RightLift.IsAbsKan (RightLift.mk s σ)) := by
  cases e
  cases eq_of_heq h
  rfl

private theorem left_congr {f g : B ⟶ X} {d : D ⟶ X} {s : D ⟶ B}
    (e : f = g) {η : d ⟶ s ≫ f} {θ : d ⟶ s ≫ g} (h : HEq η θ) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk s η)) ↔
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk s θ)) := by
  cases e
  cases eq_of_heq h
  rfl

variable [Strict M] {p : A ⟶ X} {q : B ⟶ Y}
    {f : B ⟶ A} {u : A ⟶ B} {F : Y ⟶ X} {U : X ⟶ Y}

-- The two pastes have propositionally equal base arrows. Compare the
-- cells before transporting along that equality in right_congr.
private theorem right_paste (a : Bicategory.Adjunction f u) (b : Bicategory.Adjunction F U)
    {d : D ⟶ X} {s : D ⟶ A} (ρ : s ≫ p ⟶ d) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    {e₀ : p ≫ U ≫ F = (u ≫ f) ≫ p} {e₁ : 𝟙 A ≫ p = p ≫ 𝟙 X}
    (h : p ◁ b.counit = eqToHom e₀ ≫ a.counit ▷ p ≫ eqToHom e₁) :
    HEq ((α_ (s ≫ u) q F).inv ≫ (eqToHom e ≫ ρ ▷ U) ▷ F ≫
      (α_ d U F).hom ≫ d ◁ b.counit ≫ (ρ_ d).hom)
      ((α_ (s ≫ u) f p).inv ≫ ((α_ s u f).hom ≫ s ◁ a.counit ≫ (ρ_ s).hom) ▷ p ≫ ρ) := by
  simp only [comp_whiskerRight, Category.assoc, whiskerRight_comp_symm ρ, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc ρ b.counit, comp_whiskerLeft, h]
  simp only [whiskerLeft_comp, whisker_assoc, whiskerRight_id,
    Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_comp_heq_iff,
    heq_eqToHom_comp_iff]
  rfl

private theorem left_paste (a : Bicategory.Adjunction u f) (b : Bicategory.Adjunction U F)
    {d : D ⟶ X} {s : D ⟶ A} (η : d ⟶ s ≫ p) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    {e₀ : p ≫ 𝟙 X = 𝟙 A ≫ p} {e₁ : (u ≫ f) ≫ p = p ≫ U ≫ F}
    (h : p ◁ b.unit = eqToHom e₀ ≫ a.unit ▷ p ≫ eqToHom e₁) :
    HEq (((ρ_ d).inv ≫ d ◁ b.unit ≫ (α_ d U F).inv) ≫
      (η ▷ U ≫ eqToHom e.symm) ▷ F ≫ (α_ (s ≫ u) q F).hom)
      (η ≫ ((ρ_ s).inv ≫ s ◁ a.unit ≫ (α_ s u f).inv) ▷ p ≫ (α_ (s ≫ u) f p).hom) := by
  simp only [comp_whiskerRight, Category.assoc, whiskerRight_comp_symm η, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc η b.unit, comp_whiskerLeft, h]
  simp only [whiskerLeft_comp, whisker_assoc, whiskerRight_id,
    Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp]
  simp only [← Category.assoc, comp_eqToHom_heq_iff, heq_comp_eqToHom_iff]
  rfl

/-- In a commuting square of right adjoints with commuting left adjoints,
compatibility of counits makes the image of an absolute right lift absolute. -/
theorem mapRight (a : Bicategory.Adjunction f u) (b : Bicategory.Adjunction F U)
    (w : q ≫ F = f ≫ p)
    {e₀ : p ≫ U ≫ F = (u ≫ f) ≫ p} {e₁ : 𝟙 A ≫ p = p ≫ 𝟙 X}
    (h : p ◁ b.counit = eqToHom e₀ ≫ a.counit ▷ p ≫ eqToHom e₁)
    {d : D ⟶ X} {s : D ⟶ A} (ρ : s ≫ p ⟶ d) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    (H : RightLift.IsAbsKan (RightLift.mk s ρ)) :
    Nonempty (RightLift.IsAbsKan
      (RightLift.mk (s ≫ u) (eqToHom e ≫ ρ ▷ U))) := by
  apply (isAbsKan_iff_pasteRight (rightOfAdjunction b d)
    (RightLift.mk (s ≫ u) (eqToHom e ≫ ρ ▷ U))).mpr
  apply (right_congr w (right_paste a b ρ e h)).mpr
  exact (isAbsKan_iff_pasteRight H
    (RightLift.mk (s ≫ u) ((α_ s u f).hom ≫ s ◁ a.counit ≫ (ρ_ s).hom))).mp
      ⟨rightOfAdjunction a s⟩

/-- Dual pasting and cancellation for a square compatible with the units. -/
theorem mapLeft (a : Bicategory.Adjunction u f) (b : Bicategory.Adjunction U F)
    (w : q ≫ F = f ≫ p)
    {e₀ : p ≫ 𝟙 X = 𝟙 A ≫ p} {e₁ : (u ≫ f) ≫ p = p ≫ U ≫ F}
    (h : p ◁ b.unit = eqToHom e₀ ≫ a.unit ▷ p ≫ eqToHom e₁)
    {d : D ⟶ X} {s : D ⟶ A} (η : d ⟶ s ≫ p) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    (H : LeftLift.IsAbsKan (LeftLift.mk s η)) :
    Nonempty (LeftLift.IsAbsKan
      (LeftLift.mk (s ≫ u) (η ▷ U ≫ eqToHom e.symm))) := by
  apply (isAbsKan_iff_pasteLeft (leftOfAdjunction b d)
    (LeftLift.mk (s ≫ u) (η ▷ U ≫ eqToHom e.symm))).mpr
  apply (left_congr w (left_paste a b η e h)).mpr
  exact (isAbsKan_iff_pasteLeft H
    (LeftLift.mk (s ≫ u) ((ρ_ s).inv ≫ s ◁ a.unit ≫ (α_ s u f).inv))).mp
      ⟨leftOfAdjunction a s⟩

end AbsoluteLifting

namespace DiagramLimits

open HomotopyTwoCategory SimplicialCotensor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) {A B : C} {D : HomotopyTwoCategory C}

/-- Reassociate around the diagonal square to identify the base of
the image cone or cocone. -/
theorem imageBase (u : of A ⟶ of B) (s : D ⟶ of A) :
    (s ≫ u) ≫ constant K J B = (s ≫ constant K J A) ≫ (action (K.cotensor J)).map u :=
  (Strict.assoc s u _).trans ((congrArg (s ≫ ·) (diagonal_map (K.cotensor J) u).symm).trans
    (Strict.assoc s _ _).symm)

/-- The image of the specified cone in (2.4.3). -/
def mapCone (u : of A ⟶ of B) {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    (ρ : s ≫ constant K J A ⟶ d) :
    (s ≫ u) ≫ constant K J B ⟶ d ≫ (action (K.cotensor J)).map u :=
  eqToHom (imageBase K J u s) ≫ ρ ▷ (action (K.cotensor J)).map u

/-- The image of a specified cocone. -/
def mapCocone (u : of A ⟶ of B) {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant K J A) :
    d ≫ (action (K.cotensor J)).map u ⟶ (s ≫ u) ≫ constant K J B :=
  η ▷ (action (K.cotensor J)).map u ≫ eqToHom (imageBase K J u s).symm

set_option backward.isDefEq.respectTransparency false in
/-- Expanded image cone with associators on either side of the diagonal square. -/
theorem mapCone_eq (u : of A ⟶ of B) {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    (ρ : s ≫ constant K J A ⟶ d) :
    mapCone K J u ρ = (α_ s u (constant K J B)).hom ≫
      s ◁ eqToHom (diagonal_map (K.cotensor J) u).symm ≫
      (α_ s (constant K J A) ((action (K.cotensor J)).map u)).inv ≫
      ρ ▷ (action (K.cotensor J)).map u := by
  simp only [mapCone, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Expanded image cocone with the reverse diagonal identification. -/
theorem mapCocone_eq (u : of A ⟶ of B) {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant K J A) :
    mapCocone K J u η = η ▷ (action (K.cotensor J)).map u ≫
      (α_ s (constant K J A) ((action (K.cotensor J)).map u)).hom ≫
      s ◁ eqToHom (diagonal_map (K.cotensor J) u) ≫ (α_ s u (constant K J B)).inv := by
  simp only [mapCocone, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans]

variable {K J} {f : of B ⟶ of A} {u : of A ⟶ of B}

/-- Elements 2.4.2. The right adjoint preserves this limit of a family. -/
theorem IsLimit.mapRightAdjoint {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    {ρ : s ≫ constant K J A ⟶ d} (H : IsLimit K J A d s ρ) (a : Bicategory.Adjunction f u) :
    IsLimit K J B (d ≫ (action (K.cotensor J)).map u) (s ≫ u) (mapCone K J u ρ) := by
  obtain ⟨h⟩ := H
  exact AbsoluteLifting.mapRight a (adjunction (K.cotensor J) a)
    (diagonal_map (K.cotensor J) f) (diagonal_counit (K.cotensor J) a)
    ρ (imageBase K J u s) h

/-- Elements 2.4.2. The left adjoint preserves this colimit of a family. -/
theorem IsColimit.mapLeftAdjoint {d : D ⟶ diagrams K J B} {s : D ⟶ of B}
    {η : d ⟶ s ≫ constant K J B} (H : IsColimit K J B d s η) (a : Bicategory.Adjunction f u) :
    IsColimit K J A (d ≫ (action (K.cotensor J)).map f) (s ≫ f) (mapCocone K J f η) := by
  obtain ⟨h⟩ := H
  exact AbsoluteLifting.mapLeft a (adjunction (K.cotensor J) a)
    (diagonal_map (K.cotensor J) u) (diagonal_unit (K.cotensor J) a)
    η (imageBase K J f s) h

end DiagramLimits

end

end LeanFormalizations.InfinityCosmos
