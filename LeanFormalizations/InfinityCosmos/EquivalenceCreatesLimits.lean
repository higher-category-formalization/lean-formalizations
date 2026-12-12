module

public import LeanFormalizations.InfinityCosmos.AdjunctionPreservesLimits
public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingIso
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Equivalences preserve, reflect and create limits and colimits

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 2.4.4,
for simplicial set shapes. The unit of an equivalence identifies each
cone or cocone with its image under the equivalence followed by its
inverse. For creation we apply the inverse to the supplied universal
cone or cocone and change the family along the cotensored unit. The
comparison with the supplied cell is an isomorphism of lifts.

The proof uses Mathlib's
[interchange and whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116) and
[strict bicategory transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2021, 2022 Yuma Mizuno),
[adjunctions from equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L290)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno),
[action on isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Prelax.lean#L161-L169)
by Yuma Mizuno and Calle Sönne (copyright (c) 2024 Calle Sönne),
[uniqueness of left](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L179-L190)
and [right Kan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L279-L290),
and the [left](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L195-L201)
and [right](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L363-L369) lift morphism equations
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations.InfinityCosmos.DiagramLimits

noncomputable section

section Unit

variable {M : Type u} [Bicategory.{w, v} M] {A B D X Y : M}
    {f : A ⟶ B} {g : B ⟶ A} {F : X ⟶ Y} {G : Y ⟶ X}

/-- The isomorphism from a parameterized object to its image under the
forward and inverse arrows of an equivalence. -/
def unitAt (a : 𝟙 A ≅ f ≫ g) (s : D ⟶ A) : s ≅ (s ≫ f) ≫ g :=
  (ρ_ s).symm ≪≫ whiskerLeftIso s a ≪≫ (α_ s f g).symm

/-- Naturality in the parameterized object. -/
theorem unitAt_naturality (a : 𝟙 A ≅ f ≫ g) {s t : D ⟶ A} (β : s ⟶ t) :
    (unitAt a s).hom ≫ β ▷ f ▷ g = β ≫ (unitAt a t).hom := by
  change ((ρ_ s).inv ≫ s ◁ a.hom ≫ (α_ s f g).inv) ≫ β ▷ f ▷ g =
    β ≫ (ρ_ t).inv ≫ t ◁ a.hom ≫ (α_ t f g).inv
  calc
    _ = (ρ_ s).inv ≫ (s ◁ a.hom ≫ β ▷ (f ≫ g)) ≫ (α_ t f g).inv := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable [Strict M] {p : A ⟶ X} {q : B ⟶ Y}
    (a : 𝟙 A ≅ f ≫ g) (b : 𝟙 X ≅ F ≫ G)
    {e₀ : p ≫ 𝟙 X = 𝟙 A ≫ p} {e₁ : (f ≫ g) ≫ p = p ≫ F ≫ G}
    (h : p ◁ b.hom = eqToHom e₀ ≫ a.hom ▷ p ≫ eqToHom e₁)
    {s : D ⟶ A} (e : (s ≫ f) ≫ q = (s ≫ p) ≫ F)
    (e' : ((s ≫ f) ≫ g) ≫ p = ((s ≫ f) ≫ q) ≫ G)

include h in
private theorem unitAt_whisker :
    (unitAt a s).hom ▷ p ≫ eqToHom e' ≫ eqToHom e ▷ G = (unitAt b (s ≫ p)).hom := by
  change ((ρ_ s).inv ≫ s ◁ a.hom ≫ (α_ s f g).inv) ▷ p ≫ eqToHom e' ≫ eqToHom e ▷ G =
    (ρ_ (s ≫ p)).inv ≫ (s ≫ p) ◁ b.hom ≫ (α_ (s ≫ p) F G).inv
  rw [comp_whiskerLeft, h]
  simp only [comp_whiskerRight, whiskerLeft_comp, whisker_assoc,
    Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]

variable {d : D ⟶ X}

include h in
private theorem cone_twice (ρ : s ≫ p ⟶ d) :
    eqToHom e' ≫ (eqToHom e ≫ ρ ▷ F) ▷ G =
      (unitAt a s).inv ▷ p ≫ ρ ≫ (unitAt b d).hom := by
  apply (cancel_epi ((unitAt a s).hom ▷ p)).mp
  rw [← Category.assoc _ _ (ρ ≫ _), ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp, comp_whiskerRight, ← unitAt_naturality,
    ← unitAt_whisker a b h e e']
  simp only [Category.assoc]

include h in
private theorem cocone_twice (η : d ⟶ s ≫ p) :
    (η ▷ F ≫ eqToHom e.symm) ▷ G ≫ eqToHom e'.symm =
      (unitAt b d).inv ≫ η ≫ (unitAt a s).hom ▷ p := by
  rw [Iso.eq_inv_comp, comp_whiskerRight, Category.assoc (η ▷ F ▷ G),
    ← Category.assoc (unitAt b d).hom, unitAt_naturality,
    ← unitAt_whisker a b h e e']
  simp only [Category.assoc, eqToHom_whiskerRight, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

end Unit

open HomotopyTwoCategory SimplicialCotensor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : SSet.{v}) {A B : C} {D : HomotopyTwoCategory C}
    (e : Bicategory.Equivalence (of A) (of B))

/-- The invertible unit on diagram objects, with the action's endpoint transports. -/
def diagramUnit : 𝟙 (diagrams K J A) ≅
    (action (K.cotensor J)).map e.hom ≫ (action (K.cotensor J)).map e.inv :=
  eqToIso ((action (K.cotensor J)).map_id (of A)).symm ≪≫
    (action (K.cotensor J)).map₂Iso e.unit ≪≫
    eqToIso ((action (K.cotensor J)).map_comp e.hom e.inv)

theorem diagramUnit_hom :
    (diagramUnit K J e).hom = (adjunction (K.cotensor J) e.adj).unit :=
  (adjunction_unit (K.cotensor J) e.adj).symm

variable {K J} {d : D ⟶ diagrams K J A} {s : D ⟶ of A}

/-- Applying the equivalence and its inverse transports the original cone
along the units on the summit and the diagram. -/
theorem mapCone_twice (ρ : s ≫ constant K J A ⟶ d) :
    mapCone K J e.inv (mapCone K J e.hom ρ) =
      (unitAt e.unit s).inv ▷ constant K J A ≫ ρ ≫ (unitAt (diagramUnit K J e) d).hom := by
  have h := diagonal_unit (K.cotensor J) e.adj
  rw [← diagramUnit_hom] at h
  exact cone_twice e.unit (diagramUnit K J e) h (imageBase K J e.hom s)
    (imageBase K J e.inv (s ≫ e.hom)) ρ

/-- The corresponding transport formula for cocones. -/
theorem mapCocone_twice (η : d ⟶ s ≫ constant K J A) :
    mapCocone K J e.inv (mapCocone K J e.hom η) =
      (unitAt (diagramUnit K J e) d).inv ≫ η ≫ (unitAt e.unit s).hom ▷ constant K J A := by
  have h := diagonal_unit (K.cotensor J) e.adj
  rw [← diagramUnit_hom] at h
  exact cocone_twice e.unit (diagramUnit K J e) h (imageBase K J e.hom s)
    (imageBase K J e.inv (s ≫ e.hom)) η

private def reverseAdjunction : Bicategory.Adjunction e.inv e.hom :=
  (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm).adj

/-- Elements 2.4.4. An equivalence preserves and reflects a specified limit cone. -/
theorem isLimit_mapCone_iff (ρ : s ≫ constant K J A ⟶ d) :
    IsLimit K J B (d ≫ (action (K.cotensor J)).map e.hom) (s ≫ e.hom)
      (mapCone K J e.hom ρ) ↔ IsLimit K J A d s ρ := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.mapRightAdjoint (reverseAdjunction e)⟩
  have h := H.mapRightAdjoint e.adj
  rw [mapCone_twice] at h
  exact (isLimit_transport_iff (unitAt e.unit s).symm (unitAt (diagramUnit K J e) d) ρ).mp h

/-- Elements 2.4.4. An equivalence preserves and reflects a specified colimit cocone. -/
theorem isColimit_mapCocone_iff (η : d ⟶ s ≫ constant K J A) :
    IsColimit K J B (d ≫ (action (K.cotensor J)).map e.hom) (s ≫ e.hom)
      (mapCocone K J e.hom η) ↔ IsColimit K J A d s η := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.mapLeftAdjoint e.adj⟩
  have h := H.mapLeftAdjoint (reverseAdjunction e)
  erw [mapCocone_twice e η] at h
  exact (isColimit_transport_iff (unitAt e.unit s).symm (unitAt (diagramUnit K J e) d) η).mp h

variable {t : D ⟶ of B}

/-- Pull the supplied cone back by the inverse equivalence, then return
to the original family by the inverse of the unit. -/
def liftCone (ν : t ≫ constant K J B ⟶ d ≫ (action (K.cotensor J)).map e.hom) :
    (t ≫ e.inv) ≫ constant K J A ⟶ d :=
  mapCone K J e.inv ν ≫ (unitAt (diagramUnit K J e) d).inv

/-- Pull the supplied cocone back by the inverse equivalence and the unit. -/
def liftCocone (ν : d ≫ (action (K.cotensor J)).map e.hom ⟶ t ≫ constant K J B) :
    d ⟶ (t ≫ e.inv) ≫ constant K J A :=
  (unitAt (diagramUnit K J e) d).hom ≫ mapCocone K J e.inv ν

/-- Change just the family of a limit cone. -/
theorem IsLimit.changeFamily {d' : D ⟶ diagrams K J A}
    {ρ : s ≫ constant K J A ⟶ d} (H : IsLimit K J A d s ρ) (i : d ≅ d') :
    IsLimit K J A d' s (ρ ≫ i.hom) := by
  simpa only [Iso.refl_hom, id_whiskerRight, Category.id_comp] using
    (isLimit_transport_iff (Iso.refl s) i ρ).mpr H

/-- Change just the family of a colimit cocone. -/
theorem IsColimit.changeFamily {d' : D ⟶ diagrams K J A}
    {η : d ⟶ s ≫ constant K J A} (H : IsColimit K J A d s η) (i : d ≅ d') :
    IsColimit K J A d' s (i.inv ≫ η) := by
  simpa only [Iso.refl_inv, id_whiskerRight, Category.comp_id] using
    (isColimit_transport_iff (Iso.refl s) i η).mpr H

theorem isLimit_liftCone {ν : t ≫ constant K J B ⟶ d ≫ (action (K.cotensor J)).map e.hom}
    (H : IsLimit K J B (d ≫ (action (K.cotensor J)).map e.hom) t ν) :
    IsLimit K J A d (t ≫ e.inv) (liftCone e ν) :=
  (H.mapRightAdjoint e.adj).changeFamily (unitAt (diagramUnit K J e) d).symm

theorem isColimit_liftCocone
    {ν : d ≫ (action (K.cotensor J)).map e.hom ⟶ t ≫ constant K J B}
    (H : IsColimit K J B (d ≫ (action (K.cotensor J)).map e.hom) t ν) :
    IsColimit K J A d (t ≫ e.inv) (liftCocone e ν) :=
  (H.mapLeftAdjoint (reverseAdjunction e)).changeFamily (unitAt (diagramUnit K J e) d).symm

/-- Elements 2.4.4, creation of limits up to isomorphism. The comparison
is an isomorphism of cones with its commuting triangle displayed. -/
theorem createLimit {ν : t ≫ constant K J B ⟶ d ≫ (action (K.cotensor J)).map e.hom}
    (H : IsLimit K J B (d ≫ (action (K.cotensor J)).map e.hom) t ν) :
    ∃ ρ : (t ≫ e.inv) ≫ constant K J A ⟶ d, IsLimit K J A d (t ≫ e.inv) ρ ∧
      ∃ i : RightLift.mk ((t ≫ e.inv) ≫ e.hom) (mapCone K J e.hom ρ) ≅ RightLift.mk t ν,
        i.hom.left ▷ constant K J B ≫ ν = mapCone K J e.hom ρ := by
  have h := isLimit_liftCone e H
  refine ⟨liftCone e ν, h, ?_⟩
  obtain ⟨P⟩ := (isLimit_mapCone_iff e _).mpr h
  obtain ⟨Q⟩ := H
  let i := RightLift.IsKan.uniqueUpToIso P.isKan Q.isKan
  exact ⟨i, RightLift.w i.hom⟩

/-- Elements 2.4.4, creation of colimits up to isomorphism. The comparison
is an isomorphism of cocones with its commuting triangle displayed. -/
theorem createColimit {ν : d ≫ (action (K.cotensor J)).map e.hom ⟶ t ≫ constant K J B}
    (H : IsColimit K J B (d ≫ (action (K.cotensor J)).map e.hom) t ν) :
    ∃ η : d ⟶ (t ≫ e.inv) ≫ constant K J A, IsColimit K J A d (t ≫ e.inv) η ∧
      ∃ i : LeftLift.mk ((t ≫ e.inv) ≫ e.hom) (mapCocone K J e.hom η) ≅ LeftLift.mk t ν,
        mapCocone K J e.hom η ≫ i.hom.right ▷ constant K J B = ν := by
  have h := isColimit_liftCocone e H
  refine ⟨liftCocone e ν, h, ?_⟩
  obtain ⟨P⟩ := (isColimit_mapCocone_iff e _).mpr h
  obtain ⟨Q⟩ := H
  let i := LeftLift.IsKan.uniqueUpToIso P.isKan Q.isKan
  exact ⟨i, LeftLift.w i.hom⟩

end

end LeanFormalizations.InfinityCosmos.DiagramLimits
