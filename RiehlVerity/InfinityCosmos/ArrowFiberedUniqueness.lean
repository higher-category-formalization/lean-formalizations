module

public import RiehlVerity.InfinityCosmos.ArrowEndpointPair
public import RiehlVerity.InfinityCosmos.ArrowPastingFactorization
public import LeanFormalizations.InfinityCosmos.ArrowWeakUniversalProperty
public import RiehlVerity.InfinityCosmos.FiberedEquivalence
public import LeanFormalizations.Quasicategories.SmotheringFibers

/-!
# Fibered uniqueness of arrow objects

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
the converse of Proposition 3.2.10, p. 71](https://math.jhu.edu/~eriehl/elements.pdf#page=85)
and [Exercise 3.2.ii, p. 73](https://math.jhu.edu/~eriehl/elements.pdf#page=87).
Surjectivity of the two pasting functors supplies comparison maps in both directions.
The pasting factorization places each composite in the same strict fiber as the
identity. Fullness and reflection of isomorphisms then give the two invertible
2-cells from these fibers. Equality of the pasted arrows gives the forward
triangle over the ordered product, and `Slice.reflectsEquivalence` lifts the
ambient equivalence to the homotopy 2-category of the enriched slice.
The chosen interval cotensor supplies one instance of the weak universal property.

The proof uses Mathlib's
[arrow objects and projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L79)
and [equality of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L143)
by Markus Himmel (copyright (c) 2020 Markus Himmel).
The [identity whiskering formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L81-L84)
and [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480)
are by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
The [strict identity and left unitor formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L49)
are by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
The [transport isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
is by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [strict fiber and its inclusion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/FiberedCategory/Fiber.lean#L35-L51)
are by Calle Sönne and Paul Lezeau (copyright (c) 2024 Calle Sönne).
The [action of functors on isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L481-L487)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
The [binary product lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L82-L89)
and its [composition law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L135-L140)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
The [bicategorical adjoint equivalence and triangle laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L273)
are by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe w v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

private theorem nonempty_iso_id_of_arrowPasting {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {A D E : B} {d₀ d₁ : D ⟶ A} {e₀ e₁ : E ⟶ A}
    (δ : d₀ ⟶ d₁) (ε : e₀ ⟶ e₁) (f : D ⟶ E) (g : E ⟶ D)
    (hf : Arrow.mk (f ◁ ε) = Arrow.mk δ) (hg : Arrow.mk (g ◁ δ) = Arrow.mk ε)
    (hδ : IsSmothering (arrowPasting D δ)) : Nonempty (𝟙 D ≅ f ≫ g) := by
  have hComp : (arrowPasting D δ).obj (f ≫ g) = Arrow.mk δ := by
    have h := congrArg (fun F => F.obj f) (arrowPasting_factorization D g δ hg.symm)
    exact h.symm.trans hf
  have hId : (arrowPasting D δ).obj (𝟙 D) = Arrow.mk δ := by
    refine (Arrow.mk_eq_mk_iff _ _).mpr
      ⟨Bicategory.Strict.id_comp d₀, Bicategory.Strict.id_comp d₁, ?_⟩
    simpa only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv] using
      Bicategory.id_whiskerLeft δ
  -- Both maps paste to the same arrow, so use the strict fiber over that arrow.
  obtain ⟨i⟩ := hδ.fiber_nonempty_iso ⟨𝟙 D, hId⟩ ⟨f ≫ g, hComp⟩
  exact ⟨Functor.Fiber.fiberInclusion.mapIso i⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Two isofibrations over the ordered endpoint product whose 2-cells have the weak universal
property of arrows are equivalent in the homotopy 2-category of the enriched slice. -/
theorem arrowFiberedUniqueness (K : InfinityCosmos C) {A D E : C} [HasBinaryProduct A A]
    {d₀ d₁ : D ⟶ A} {e₀ e₁ : E ⟶ A}
    (hd : K.isofibrations (prod.lift d₁ d₀)) (he : K.isofibrations (prod.lift e₁ e₀))
    (δ : ofHom d₀ ⟶ ofHom d₁) (ε : ofHom e₀ ⟶ ofHom e₁)
    (hδ : ∀ X : C, IsSmothering (arrowPasting (of X) δ))
    (hε : ∀ X : C, IsSmothering (arrowPasting (of X) ε)) :
    Nonempty (Bicategory.Equivalence (of (Slice.mk (prod.lift d₁ d₀) hd))
      (of (Slice.mk (prod.lift e₁ e₀) he))) := by
  obtain ⟨f, hf⟩ := (hε D).surjective (Arrow.mk δ)
  obtain ⟨g, hg⟩ := (hδ E).surjective (Arrow.mk ε)
  have hf₁ : f ≫ e₁ = d₁ := congrArg Arrow.right hf
  have hf₀ : f ≫ e₀ = d₀ := congrArg Arrow.left hf
  have hfOver := (prod.comp_lift (C := C) f e₁ e₀).trans
    (congrArg₂ (prod.lift (C := C)) hf₁ hf₀)
  let fSlice : Slice.mk (prod.lift d₁ d₀) hd ⟶ Slice.mk (prod.lift e₁ e₀) he :=
    Slice.homMk f hfOver
  obtain ⟨η⟩ := nonempty_iso_id_of_arrowPasting δ ε f g hf hg (hδ D)
  obtain ⟨θ⟩ := nonempty_iso_id_of_arrowPasting ε δ g f hg hf (hε E)
  obtain ⟨_, equiv, _⟩ := Slice.reflectsEquivalence fSlice η θ.symm
  exact ⟨equiv⟩

/-- An isofibration whose 2-cell has the weak universal property of arrows is fibered
equivalent to the ordered endpoint pair of the chosen interval cotensor. -/
theorem arrowFiberedUniqueness_intervalCotensor (K : InfinityCosmos C) {A D : C}
    [HasBinaryProduct A A] {d₀ d₁ : D ⟶ A}
    (hd : K.isofibrations (prod.lift d₁ d₀)) (δ : ofHom d₀ ⟶ ofHom d₁)
    (hδ : ∀ X : C, IsSmothering (arrowPasting (of X) δ)) :
    Nonempty (Bicategory.Equivalence (of (Slice.mk (prod.lift d₁ d₀) hd))
      (of (Slice.mk (prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1)
        ((K.cotensor Δ[1] A).intervalEndpoint 0)) (K.isofibration_intervalEndpointPair A)))) :=
  arrowFiberedUniqueness K hd (K.isofibration_intervalEndpointPair A) δ (K.cotensor Δ[1] A).genericArrow
    hδ (fun X => K.genericArrowPasting_isSmothering X A)

end LeanFormalizations.InfinityCosmos
