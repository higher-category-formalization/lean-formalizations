module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingComposition
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingAdjunction
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Absolute liftings preserved by every 2-functor

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma B.5.1, pp. 433–434.
In diagrammatic order the two triangles read k ≫ f = l and l ≫ u = k.
Interchange reduces the paste of uν with the first counit to ν itself.
Cancel the absolute right lifting supplied by the first adjunction using
Elements 2.4.1. This argument needs just the restricted counit identity.
Its dual needs just the restricted unit identity. The same cancellation
applies to the images of the specified cells, because a 2-functor maps
the two adjunctions and preserves the pasting equation. These are the two
directions used for totalization and geometric realization in 2.3.15.

We use Mathlib's [interchange law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116)
and [strictness laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L39-L78)
by Yuma Mizuno (copyright (c) 2021 and 2022 Yuma Mizuno),
[absolute left lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/Adjunction.lean#L128-L200)
by Yuma Mizuno (copyright (c) 2024 Yuma Mizuno),
[images of adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno),
[strict compositors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L42-L48)
by Calle Sönne (copyright (c) 2025 Calle Sönne), and
[images of equality cells](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Prelax.lean#L202-L205)
by Yuma Mizuno and Calle Sönne (copyright (c) 2024 Calle Sönne).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w u' v' w'

namespace LeanFormalizations.InfinityCosmos.AdjunctionUnderLifting

open AbsoluteLifting AbsoluteLiftingAdjunction

variable {M : Type u} [Bicategory.{w, v} M] [Strict M] {A B C : M}
  {k : B ⟶ A} {l : B ⟶ C} {r : C ⟶ B} {f : A ⟶ C} {u : C ⟶ A}


private theorem pasted (a : f ⊣ u) (b : l ⊣ r) (p : k ≫ f = l) (q : l ≫ u = k)
    (hc : l ◁ a.counit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id])) :
    (α_ r k f).inv ≫ (eqToHom (show r ≫ k = (r ≫ l) ≫ u by rw [Strict.assoc, q]) ≫
      b.counit ▷ u ≫ (λ_ u).hom) ▷ f ≫ a.counit =
        eqToHom (congrArg (r ≫ ·) p) ≫ b.counit := by
  have e := congrArg (fun z ↦ eqToHom (show r ≫ k ≫ f = (r ≫ l) ≫ u ≫ f by
      rw [Strict.assoc, ← Strict.assoc l, q]) ≫ z ≫ (λ_ (𝟙 C)).hom)
    (whisker_exchange b.counit a.counit).symm
  rw [comp_whiskerLeft, hc, id_whiskerLeft, whiskerRight_id] at e
  simpa only [comp_whiskerRight, whiskerRight_comp_symm b.counit,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using e

omit [Strict M] in
/-- Cancel the absolute lift given by the first adjunction. It suffices for
the paste to be the counit of the second, after identifying the bases. -/
theorem of_paste (a : f ⊣ u) (b : l ⊣ r) (p : k ≫ f = l) (ρ : r ≫ k ⟶ u)
    (h : (α_ r k f).inv ≫ ρ ▷ f ≫ a.counit = eqToHom (congrArg (r ≫ ·) p) ≫ b.counit) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk r ρ)) := by
  subst l
  rw [eqToHom_refl, Category.id_comp] at h
  apply (isAbsKan_iff_pasteRight (isAbsoluteRightKanLift a) (RightLift.mk r ρ)).mpr
  change Nonempty (RightLift.IsAbsKan (RightLift.mk r ((α_ r k f).inv ≫ ρ ▷ f ≫ a.counit)))
  rw [h]
  exact ⟨isAbsoluteRightKanLift b⟩

variable {N : Type u'} [Bicategory.{w', v'} N] [Strict N]

/-- Preservation of the given lifting cell, with no continuity or local
equivalence assumption on the 2-functor. -/
theorem map_of_paste (F : StrictPseudofunctor M N)
    (a : f ⊣ u) (b : l ⊣ r) (p : k ≫ f = l) (ρ : r ≫ k ⟶ u)
    (h : (α_ r k f).inv ≫ ρ ▷ f ≫ a.counit = eqToHom (congrArg (r ≫ ·) p) ≫ b.counit) :
    Nonempty (RightLift.IsAbsKan
      (RightLift.mk (F.map r) (eqToHom (F.map_comp r k).symm ≫ F.map₂ ρ))) := by
  have e := congrArg (fun z ↦ eqToHom (show F.map r ≫ F.map k ≫ F.map f =
      F.map (r ≫ k ≫ f) by rw [F.map_comp, F.map_comp]) ≫
      F.map₂ z ≫ eqToHom (F.map_id C)) h
  apply of_paste (F.mapAdjunction a) (F.mapAdjunction b)
    ((F.map_comp k f).symm.trans (congrArg F.map p))
  simp only [Strict.associator_eqToIso, eqToIso.inv, F.map₂_comp,
    F.map₂_whisker_right, F.mapComp_eq_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
    Category.assoc, eqToHom_trans_assoc] at e
  simpa only [Strict.associator_eqToIso, eqToIso.inv, comp_whiskerRight, eqToHom_whiskerRight,
    F.mapAdjunction_counit', Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using e
/-- Elements B.5.1. Only the counit identity of the adjunction under B
is needed for this direction. The lifting cell is the given ν whiskered by u. -/
theorem right (a : f ⊣ u) (b : l ⊣ r) (p : k ≫ f = l) (q : l ≫ u = k)
    (hc : l ◁ a.counit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id])) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk r
      (eqToHom (show r ≫ k = (r ≫ l) ≫ u by rw [Strict.assoc, q]) ≫
        b.counit ▷ u ≫ (λ_ u).hom))) :=
  of_paste a b p _ (pasted a b p q hc)

/-- The actual image of uν is an absolute right lifting under every 2-functor. -/
theorem map_right (F : StrictPseudofunctor M N)
    (a : f ⊣ u) (b : l ⊣ r) (p : k ≫ f = l) (q : l ≫ u = k)
    (hc : l ◁ a.counit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id])) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (F.map r)
      (eqToHom (F.map_comp r k).symm ≫ F.map₂
        (eqToHom (show r ≫ k = (r ≫ l) ≫ u by rw [Strict.assoc, q]) ≫
          b.counit ▷ u ≫ (λ_ u).hom)))) :=
  map_of_paste F a b p _ (pasted a b p q hc)

private theorem pastedLeft (a : u ⊣ f) (b : r ⊣ l) (p : k ≫ f = l) (q : l ≫ u = k)
    (hu : l ◁ a.unit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id])) :
    a.unit ≫ ((λ_ u).inv ≫ b.unit ▷ u ≫
      eqToHom (show (r ≫ l) ≫ u = r ≫ k by rw [Strict.assoc, q])) ▷ f ≫
      (α_ r k f).hom = b.unit ≫ eqToHom (congrArg (r ≫ ·) p.symm) := by
  have e := congrArg (fun z ↦ (λ_ (𝟙 C)).inv ≫ z ≫
      eqToHom (show (r ≫ l) ≫ u ≫ f = r ≫ k ≫ f by rw [Strict.assoc, ← Strict.assoc l, q]))
    (whisker_exchange b.unit a.unit)
  rw [comp_whiskerLeft, hu, id_whiskerLeft, whiskerRight_id] at e
  simpa only [comp_whiskerRight, whiskerRight_comp_symm b.unit,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
    eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Category.comp_id] using e

omit [Strict M] in
/-- Cancellation with reversed 2-cells. -/
theorem of_paste_left (a : u ⊣ f) (b : r ⊣ l) (p : k ≫ f = l) (ρ : u ⟶ r ≫ k)
    (h : a.unit ≫ ρ ▷ f ≫ (α_ r k f).hom = b.unit ≫ eqToHom (congrArg (r ≫ ·) p.symm)) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk r ρ)) := by
  subst l
  rw [eqToHom_refl, Category.comp_id] at h
  apply (isAbsKan_iff_pasteLeft a.isAbsoluteLeftKanLift (LeftLift.mk r ρ)).mpr
  change Nonempty (LeftLift.IsAbsKan (LeftLift.mk r (a.unit ≫ ρ ▷ f ≫ (α_ r k f).hom)))
  rw [h]
  exact ⟨b.isAbsoluteLeftKanLift⟩

/-- The dual paste is also preserved by every 2-functor. -/
theorem map_of_paste_left (F : StrictPseudofunctor M N)
    (a : u ⊣ f) (b : r ⊣ l) (p : k ≫ f = l) (ρ : u ⟶ r ≫ k)
    (h : a.unit ≫ ρ ▷ f ≫ (α_ r k f).hom = b.unit ≫ eqToHom (congrArg (r ≫ ·) p.symm)) :
    Nonempty (LeftLift.IsAbsKan
      (LeftLift.mk (F.map r) (F.map₂ ρ ≫ eqToHom (F.map_comp r k)))) := by
  have e := congrArg (fun z ↦ eqToHom (F.map_id C).symm ≫ F.map₂ z ≫
      eqToHom (show F.map (r ≫ k ≫ f) = F.map r ≫ F.map k ≫ F.map f by
        rw [F.map_comp, F.map_comp])) h
  apply of_paste_left (F.mapAdjunction a) (F.mapAdjunction b)
    ((F.map_comp k f).symm.trans (congrArg F.map p))
  simp only [Strict.associator_eqToIso, eqToIso.hom, F.map₂_comp,
    F.map₂_whisker_right, F.mapComp_eq_eqToIso, eqToIso.inv, PrelaxFunctor.map₂_eqToHom,
    Category.assoc, eqToHom_trans] at e
  simpa only [Strict.associator_eqToIso, eqToIso.hom, comp_whiskerRight, eqToHom_whiskerRight,
    F.mapAdjunction_unit', Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using e
/-- The dual gives the absolute left lifting for the colimit application. -/
theorem left (a : u ⊣ f) (b : r ⊣ l) (p : k ≫ f = l) (q : l ≫ u = k)
    (hu : l ◁ a.unit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id])) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk r
      ((λ_ u).inv ≫ b.unit ▷ u ≫
        eqToHom (show (r ≫ l) ≫ u = r ≫ k by rw [Strict.assoc, q])))) :=
  of_paste_left a b p _ (pastedLeft a b p q hu)

/-- The actual image of the dual cell is an absolute left lifting. -/
theorem map_left (F : StrictPseudofunctor M N)
    (a : u ⊣ f) (b : r ⊣ l) (p : k ≫ f = l) (q : l ≫ u = k)
    (hu : l ◁ a.unit = eqToHom (by rw [← Strict.assoc, q, p, Strict.comp_id])) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk (F.map r)
      (F.map₂ ((λ_ u).inv ≫ b.unit ▷ u ≫
        eqToHom (show (r ≫ l) ≫ u = r ≫ k by rw [Strict.assoc, q])) ≫
        eqToHom (F.map_comp r k)))) :=
  map_of_paste_left F a b p _ (pastedLeft a b p q hu)

end LeanFormalizations.InfinityCosmos.AdjunctionUnderLifting
