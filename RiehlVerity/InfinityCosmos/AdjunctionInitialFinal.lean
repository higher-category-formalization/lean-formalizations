module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingComposition
public import RiehlVerity.InfinityCosmos.DiagramRestrictionAdjunction

/-!
# Left adjoints of simplicial weights are initial and right adjoints are final

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 2.4.6 for
simplicial indexing sets in an arbitrary ∞-cosmos. Paste a restricted cone
with the absolute right lift given by the restriction adjunction, or a
restricted cocone with the dual absolute left lift. Interchange and the
diagonal equations identify each paste with the original specified cell
up to a change of the base arrow. Cancellation gives the two equivalences
of absolute lifting properties.

The calculations use Mathlib's
[whiskering and interchange laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116)
and [reassociation of right whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L344-L346)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strict bicategory transport laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[composition of equality cells](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L48-L64)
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

variable {M : Type u} [Bicategory.{w, v} M] [Strict M] {A X Y D : M}
    {F : Y ⟶ X} {G : X ⟶ Y} {p : A ⟶ X} {q : A ⟶ Y} {s : D ⟶ A}
    (b : Bicategory.Adjunction F G)

private theorem restrict_pasteRight (w : q ≫ F = p)
    {eε : p ≫ (G ≫ F) = p ≫ 𝟙 X} (h : p ◁ b.counit = eqToHom eε)
    {d : D ⟶ X} (ρ : s ≫ p ⟶ d) (e : s ≫ q = (s ≫ p) ≫ G) :
    (α_ s q F).inv ≫ (eqToHom e ≫ ρ ▷ G) ▷ F ≫
      (α_ d G F).hom ≫ d ◁ b.counit ≫ (ρ_ d).hom =
        transportRight (Iso.refl s) (eqToIso w) (Iso.refl d) ρ := by
  simp only [comp_whiskerRight, Category.assoc, whiskerRight_comp_symm ρ, Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc ρ b.counit, comp_whiskerLeft, h]
  simp only [transportRight, whiskerRight_id,
    Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, Iso.refl_hom, id_whiskerRight,
    Category.id_comp]

private theorem restrict_pasteLeft (w : p ≫ G = q)
    {eη : q ≫ 𝟙 Y = q ≫ (F ≫ G)} (h : q ◁ b.unit = eqToHom eη)
    {d : D ⟶ Y} (η : d ⟶ s ≫ q) (e : s ≫ p = (s ≫ q) ≫ F) :
    ((ρ_ d).inv ≫ d ◁ b.unit ≫ (α_ d F G).inv) ≫
      (η ▷ F ≫ eqToHom e.symm) ▷ G ≫ (α_ s p G).hom =
        transportLeft (Iso.refl s) (eqToIso w) (Iso.refl d) η := by
  simp only [comp_whiskerRight, Category.assoc, whiskerRight_comp_symm η, Iso.inv_hom_id_assoc]
  rw [whisker_exchange_assoc η b.unit, comp_whiskerLeft, h]
  simp only [transportLeft, whiskerRight_id,
    Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Iso.refl_inv, id_whiskerRight,
    Category.comp_id]

/-- Right whiskering by `G` preserves and reflects absolute right liftings through `p`
when `q ≫ F = p` and the counit on `p` is the indicated equality cell. -/
theorem isAbsKan_iff_restrictRight (w : q ≫ F = p)
    {eε : p ≫ (G ≫ F) = p ≫ 𝟙 X} (h : p ◁ b.counit = eqToHom eε)
    {d : D ⟶ X} (ρ : s ≫ p ⟶ d) (e : s ≫ q = (s ≫ p) ≫ G) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ)) ↔
      Nonempty (RightLift.IsAbsKan (RightLift.mk s (eqToHom e ≫ ρ ▷ G))) := by
  have hp := (isAbsKan_iff_pasteRight (rightOfAdjunction b d)
    (RightLift.mk s (eqToHom e ≫ ρ ▷ G))).symm
  change Nonempty (RightLift.IsAbsKan (RightLift.mk s ((α_ s q F).inv ≫
    (eqToHom e ≫ ρ ▷ G) ▷ F ≫ (α_ d G F).hom ≫ d ◁ b.counit ≫ (ρ_ d).hom))) ↔ _ at hp
  rw [restrict_pasteRight b w h ρ e] at hp
  exact (isAbsKan_transportRight_iff (Iso.refl s) (eqToIso w) (Iso.refl d) ρ).symm.trans hp

/-- Right whiskering by `F` preserves and reflects absolute left liftings through `q`
when `p ≫ G = q` and the unit on `q` is the indicated equality cell. -/
theorem isAbsKan_iff_restrictLeft (w : p ≫ G = q)
    {eη : q ≫ 𝟙 Y = q ≫ (F ≫ G)} (h : q ◁ b.unit = eqToHom eη)
    {d : D ⟶ Y} (η : d ⟶ s ≫ q) (e : s ≫ p = (s ≫ q) ≫ F) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk s η)) ↔
      Nonempty (LeftLift.IsAbsKan (LeftLift.mk s (η ▷ F ≫ eqToHom e.symm))) := by
  have hp := (isAbsKan_iff_pasteLeft (leftOfAdjunction b d)
    (LeftLift.mk s (η ▷ F ≫ eqToHom e.symm))).symm
  change Nonempty (LeftLift.IsAbsKan (LeftLift.mk s (((ρ_ d).inv ≫ d ◁ b.unit ≫
    (α_ d F G).inv) ≫ (η ▷ F ≫ eqToHom e.symm) ▷ G ≫ (α_ s p G).hom))) ↔ _ at hp
  rw [restrict_pasteLeft b w h η e] at hp
  exact (isAbsKan_transportLeft_iff (Iso.refl s) (eqToIso w) (Iso.refl d) η).symm.trans hp

end AbsoluteLifting

namespace DiagramLimits

open HomotopyTwoCategory AbsoluteLifting

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) {I J : SSet.{v}} {k : I ⟶ J} {r : J ⟶ I}

/-- Elements 2.4.6 for simplicial weights. A left adjoint is initial relative
to any ∞-cosmos. -/
theorem isInitial_of_leftAdjoint (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    IsInitial K k := by
  intro A D d s ρ
  exact isAbsKan_iff_restrictRight (restrictionAdjunction K A a)
    (constant_restriction K A r).symm (constant_restrictionAdjunction_counit K A a)
    ρ (restrictedBase K A k s)

/-- Elements 2.4.6 for simplicial weights. A right adjoint is final relative
to any ∞-cosmos. -/
theorem isFinal_of_rightAdjoint (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    IsFinal K r := by
  intro A D d s η
  exact isAbsKan_iff_restrictLeft (restrictionAdjunction K A a)
    (constant_restriction K A k).symm (constant_restrictionAdjunction_unit K A a)
    η (restrictedBase K A r s)

end DiagramLimits

end

end LeanFormalizations.InfinityCosmos
