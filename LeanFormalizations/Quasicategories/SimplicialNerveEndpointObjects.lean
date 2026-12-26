module

public import LeanFormalizations.Quasicategories.EnrichedOverNerve
import LeanFormalizations.Quasicategories.SimplicialThickeningJoin

/-!
# Strict enriched endpoints in the simplicial nerve

If the enriched homs into an object are terminal, its overcategory in the
simplicial nerve projects isomorphically onto the nerve. The dual assertion
uses terminal enriched homs out of the object. In each degree the result
is the uniqueness of the mixed simplex in the join with the point.

This gives the strict enriched case of the comparison in
[HTT §1.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=63), with
independent object and enriching universes as required for the category of
spaces in the converse of HTT Proposition 5.3.3.3.
-/

public section

open CategoryTheory ConcreteCategory EnrichedCategory Limits Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

open EnrichedOver SSet

private theorem existsUnique_standardJoinExtension {X Y Z : SSet.{u}}
    {i : X ⟶ Z} {j : Y ⟶ Z} (h : UniqueMixedSimplices i j) {p q : ℕ}
    (a : Δ[p] ⟶ X) (b : Δ[q] ⟶ Y) :
    ∃! t : simplicialJoin (Δ[p] : SSet.{u}) Δ[q] ⟶ Z,
      simplicialJoinInl _ _ ≫ t = a ≫ i ∧ simplicialJoinInr _ _ ≫ t = b ≫ j := by
  let e := simplicialJoinStdIso.{u} p q
  obtain ⟨t, ht, huniq⟩ := h a b
  refine ⟨e.hom ≫ t, ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
  · simpa only [e, ← Category.assoc, simplicialJoinStdIso_inl] using ht.1
  · simpa only [e, ← Category.assoc, simplicialJoinStdIso_inr] using ht.2
  have hst : e.inv ≫ s = t := huniq _ ⟨by
    dsimp only [e]
    rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc, hs.1],
    by
      dsimp only [e]
      rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc, hs.2]⟩
  rw [← hst, Iso.hom_inv_id_assoc]

variable {C : Type (max u v)} [Category.{v} C] [SimplicialCategory C]

@[simp]
private theorem nerve_map_id :
    SimplicialNerve.map (EnrichedFunctor.id SSet.{v} C) = 𝟙 (SimplicialNerve C) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro σ
  let F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) C := σ
  change F.comp SSet (EnrichedFunctor.id SSet C) = F
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun a b ↦ ?_
  exact (Category.comp_id _).trans (Category.comp_id _)

private theorem nervePoint_comp_constant (x : C) :
    nervePoint x ≫ SimplicialNerve.map (constant SSet.{v} C x) = nervePoint x :=
  nervePoint_map x _

/-- If all enriched homs into an object are terminal, its overcategory in
the simplicial nerve is isomorphic to the nerve via the actual projection. -/
theorem isIso_leftJoinExtensionsProjection_nervePoint_of_isTerminal
    (x : C) (hx : ∀ y : C, IsTerminal (y ⟶[SSet.{v}] x)) :
    IsIso (leftJoinExtensionsProjection (nervePoint x)) := by
  let p := nervePoint x
  have hm := uniqueMixedSimplices_simplicialNerve (EnrichedFunctor.id SSet.{v} C)
    (constant SSet.{v} C x) fun y _ ↦ hx y
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  rw [Function.bijective_iff_existsUnique]
  intro b
  let base : Δ[n] ⟶ SimplicialNerve C := SSet.yonedaEquiv.symm b
  have hjoin : ∃! t : simplicialJoin (Δ[n] : SSet.{max u v}) Δ[0] ⟶ SimplicialNerve C,
      simplicialJoinInl _ _ ≫ t = base ∧ simplicialJoinInr _ _ ≫ t = p := by
    simpa only [nerve_map_id (C := C), Category.comp_id, p, nervePoint_comp_constant] using
      existsUnique_standardJoinExtension hm base p
  obtain ⟨t, ht, huniq⟩ := hjoin
  let e := leftJoinExtensionsSimplexEquiv p ⦋n⦌
  refine ⟨e.symm ⟨t, ht.2⟩, ?_, fun s hs ↦ ?_⟩
  · change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ t) = b
    rw [ht.1, Equiv.apply_symm_apply]
  · apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact huniq _ ⟨SSet.yonedaEquiv.injective (hs.trans (Equiv.apply_symm_apply _ _).symm),
      (e s).property⟩

/-- If all enriched homs out of an object are terminal, its undercategory in
the simplicial nerve is isomorphic to the nerve via the actual projection. -/
theorem isIso_joinExtensionsProjection_nervePoint_of_isTerminal
    (x : C) (hx : ∀ y : C, IsTerminal (x ⟶[SSet.{v}] y)) :
    IsIso (joinExtensionsProjection (nervePoint x)) := by
  let p := nervePoint x
  have hm := uniqueMixedSimplices_simplicialNerve (constant SSet.{v} C x)
    (EnrichedFunctor.id SSet.{v} C) fun _ y ↦ hx y
  apply (NatTrans.isIso_iff_isIso_app _).2
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  rw [Function.bijective_iff_existsUnique]
  intro b
  let base : Δ[n] ⟶ SimplicialNerve C := SSet.yonedaEquiv.symm b
  have hjoin : ∃! t : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[n] ⟶ SimplicialNerve C,
      simplicialJoinInl _ _ ≫ t = p ∧ simplicialJoinInr _ _ ≫ t = base := by
    simpa only [nerve_map_id (C := C), Category.comp_id, p, nervePoint_comp_constant] using
      existsUnique_standardJoinExtension hm p base
  obtain ⟨t, ht, huniq⟩ := hjoin
  let e := joinExtensionsSimplexEquiv p ⦋n⦌
  refine ⟨e.symm ⟨t, ht.1⟩, ?_, fun s hs ↦ ?_⟩
  · change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ t) = b
    rw [ht.2, Equiv.apply_symm_apply]
  · apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact huniq _ ⟨(e s).property,
      SSet.yonedaEquiv.injective (hs.trans (Equiv.apply_symm_apply _ _).symm)⟩

end LeanFormalizations.Quasicategories
