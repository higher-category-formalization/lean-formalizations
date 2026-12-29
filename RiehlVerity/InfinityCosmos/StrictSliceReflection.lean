module

public import RiehlVerity.InfinityCosmos.FiberedEquivalence

/-!
# Reflection of equivalences by a strict slice

[Riehl–Verity, Elements, Exercise 3.6.i](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=114).
Only one instance of the [B.4.4 lifting property](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=446)
is needed, at the domain of the target and with its projection as endpoint.
The class of allowed projections is arbitrary, so in particular it can be
the isofibrations. The proof uses the ambient 2-category directly.

Generalizes the inverse correction in
[the homotopy 2-category proof](https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/RiehlVerity/InfinityCosmos/FiberedEquivalence.lean#L156-L185).
Uses Mathlib's [adjointification](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L289)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.StrictSlice

open HomotopyTwoCategory (transportRightAdjoint)

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {B : D} {P : MorphismProperty D} {X Y : StrictSlice P B} (f : X ⟶ Y)
    (lift : ∀ (g : Y.left ⟶ X.left) (α : g ≫ X.hom ≅ Y.hom),
      ∃ (r : Y.left ⟶ X.left) (h : r ≫ X.hom = Y.hom) (β : g ≅ r),
        whiskerRightIso β X.hom ≪≫ eqToIso h = α)

include lift

/-- For an ambient adjoint equivalence, the corrected inverse is strictly
over the base. Its comparison lies over exactly the isomorphism induced by
the given counit. Forgetting the lifted adjunction recovers its transport. -/
theorem rectifyInverse {g : Y.left ⟶ X.left} (a : Bicategory.Adjunction f.left g)
    [hu : IsIso a.unit] [hc : IsIso a.counit] :
    ∃ (t : Y ⟶ X) (β : g ≅ t.left) (b : Bicategory.Adjunction f t),
      IsIso b.unit ∧ IsIso b.counit ∧
      whiskerRightIso β X.hom ≪≫ eqToIso (triangle t) =
        inverseProjectionIso (triangle f) (asIso a.counit) ∧
      (forget P B).mapAdjunction b = transportRightAdjoint a β.symm := by
  obtain ⟨r, hr, β, hβ⟩ := lift g (inverseProjectionIso (triangle f) (asIso a.counit))
  let t : Y ⟶ X := homMk r hr
  let a' := transportRightAdjoint a β.symm
  have hu' : IsIso a'.unit := by
    change IsIso (a.unit ≫ f.left ◁ β.hom)
    infer_instance
  have hc' : IsIso a'.counit := by
    change IsIso (β.inv ▷ f.left ≫ a.counit)
    infer_instance
  have h := counit_over (triangle f) (asIso a.counit) hr β hβ
  let e := equivalenceOfCounitOver f t a' (hu := hu') (hc := hc') h
  refine ⟨t, β, e.adj, e.unit.isIso_hom, e.counit.isIso_hom, hβ, ?_⟩
  apply Bicategory.Adjunction.ext
  · erw [StrictPseudofunctor.mapAdjunction_unit']
    exact (Category.id_comp _).trans (Category.comp_id a'.unit)
  · erw [StrictPseudofunctor.mapAdjunction_counit']
    exact (Category.id_comp _).trans (Category.comp_id a'.counit)


/-- Exercise 3.6.i. Arbitrary inverse data suffice. The forward triangle
is unchanged and the new strict inverse is isomorphic to the original
ambient inverse. Adjointification can change the supplied counit. -/
theorem reflectsEquivalence {g : Y.left ⟶ X.left}
    (η : 𝟙 X.left ≅ f.left ≫ g) (ε : g ≫ f.left ≅ 𝟙 Y.left) :
    ∃ e : Bicategory.Equivalence X Y, e.hom = f ∧ Nonempty (g ≅ e.inv.left) := by
  let a := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  obtain ⟨t, β, b, hu, hc, _, _⟩ := rectifyInverse f lift (g := g) a.adj
    (hu := a.unit.isIso_hom) (hc := a.counit.isIso_hom)
  exact ⟨⟨f, t, asIso b.unit, asIso b.counit, Iso.ext b.left_triangle⟩, rfl, ⟨β⟩⟩

/-- Forgetting to domains detects equivalences of a fixed strict triangle. -/
theorem equivalence_iff :
    (∃ e : Bicategory.Equivalence X Y, e.hom = f) ↔
      ∃ e : Bicategory.Equivalence X.left Y.left, e.hom = f.left := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨mapEquivalence (forget P B) e, rfl⟩
  · rintro ⟨e, h⟩
    have η := e.unit
    have ε := e.counit
    rw [h] at η ε
    obtain ⟨e', he, _⟩ := reflectsEquivalence f lift η ε
    exact ⟨e', he⟩

end LeanFormalizations.InfinityCosmos.StrictSlice
