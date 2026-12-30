module

public import RiehlVerity.InfinityCosmos.PullbackWeakUniversalProperty

import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryIsofibration
import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse

/-!
# Right properness of ∞-cosmoi

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.3.3, pp. 74–75](https://math.jhu.edu/~eriehl/elements.pdf#page=88).
Essential surjectivity of postcomposition by the given equivalence supplies
one leg of the inverse. Isofibration lifting supplies the other leg and its
comparison to the identity. Full faithfulness of postcomposition supplies the
compatibility of the 2-cells on the two projections. The weak universal
property then gives the second inverse 2-cell in the homotopy 2-category.

The proof uses Mathlib's
[bicategorical associators and unitors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L68-L73),
[whiskering of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L244)
and [postcomposition functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
[Object preimages under essentially surjective functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EssentialImage.lean#L122-L131)
are by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).
[Preimages of morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L85-L88)
and [of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L110-L117)
are by Kim Morrison (copyright (c) 2018 Kim Morrison).
[Pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L49-L64)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Associativity of composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Basic.lean#L234-L241)
is by Stephen Morgan, Kim Morrison, Johannes Hölzl and Reid Barton
(copyright (c) 2017 Kim Morrison).
[Equality of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L143)
is by Markus Himmel (copyright (c) 2020 Markus Himmel).
[Transport isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
[Composition of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L130-L143)
and [packaging invertible morphisms as isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L273-L281)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits SimplicialCategory
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {P A E B : C} {q : P ⟶ A} {g : P ⟶ E} {f : A ⟶ B} {p : E ⟶ B}

/-- The projection to the domain of the isofibration has a two-sided inverse
up to invertible 2-cells in the homotopy 2-category. -/
theorem exists_inverse_of_isPullback (K : InfinityCosmos C) (sq : IsPullback q g f p)
    (hp : K.isofibrations p) (hf : IsRepresentableEquivalence f) :
    ∃ h : of E ⟶ of P,
      Nonempty (𝟙 (of P) ≅ ofHom g ≫ h) ∧ Nonempty (h ≫ ofHom g ≅ 𝟙 (of E)) := by
  -- Lift the leg over the base along the isofibration and use 1-cell induction.
  let F := Bicategory.postcomp (of E) (ofHom f)
  let : F.IsEquivalence := isEquivalence_postcomp K hf E
  let a := F.objPreimage (ofHom p)
  let δ : 𝟙 (of E) ≫ ofHom p ≅ a ≫ ofHom f :=
    (λ_ (ofHom p)) ≪≫ (F.objObjPreimageIso (ofHom p)).symm
  obtain ⟨e, he, β, _⟩ := exists_liftIso_of_isofibration K hp δ
  obtain ⟨h, ⟨_, hg⟩, _⟩ := pullback_oneCellInduction sq a e he.symm
  let ε : h ≫ ofHom g ≅ 𝟙 (of E) := eqToIso hg ≪≫ β.symm

  -- Construct the projection of the other inverse 2-cell to E.
  let x : of P ⟶ of P := 𝟙 (of P)
  let y : of P ⟶ of P := ofHom g ≫ h
  let γ : x ≫ ofHom g ≅ y ≫ ofHom g :=
    (λ_ (ofHom g)) ≪≫ (ρ_ (ofHom g)).symm ≪≫
      Bicategory.whiskerLeftIso (ofHom g) ε.symm ≪≫ (α_ (ofHom g) h (ofHom g)).symm
  have boundary (z : of P ⟶ of P) :
      (z ≫ ofHom q) ≫ ofHom f = (z ≫ ofHom g) ≫ ofHom p := by
    change ((show P ⟶ P from z) ≫ q) ≫ f = ((show P ⟶ P from z) ≫ g) ≫ p
    rw [Category.assoc, Category.assoc, sq.w]
  -- Full faithfulness gives the compatible projection to A from its image in B.
  let G := Bicategory.postcomp (of P) (ofHom f)
  let : G.IsEquivalence := isEquivalence_postcomp K hf P
  let γB : G.obj (x ≫ ofHom q) ≅ G.obj (y ≫ ofHom q) :=
    eqToIso (boundary x) ≪≫ Bicategory.whiskerRightIso γ (ofHom p) ≪≫
      (eqToIso (boundary y)).symm
  let γA : x ≫ ofHom q ≅ y ≫ ofHom q := G.preimageIso γB
  have compatible : Arrow.mk (γA.hom ▷ ofHom f) = Arrow.mk (γ.hom ▷ ofHom p) := by
    refine (Arrow.mk_eq_mk_iff _ _).mpr ⟨boundary x, boundary y, ?_⟩
    change G.map (G.preimage γB.hom) = _
    rw [Functor.map_preimage]
    rfl
  obtain ⟨τ, hτq, hτg⟩ := K.pullback_twoCellInduction sq hp γA.hom γ.hom compatible
  let : IsIso (τ ▷ ofHom q) := by rw [hτq]; infer_instance
  let : IsIso (τ ▷ ofHom g) := by rw [hτg]; infer_instance
  let : IsIso τ := K.pullback_twoCellConservativity sq hp τ
  exact ⟨h, ⟨asIso τ⟩, ⟨ε⟩⟩

/-- Right properness of an ∞-cosmos (Elements, Proposition 3.3.3). -/
theorem isRepresentableEquivalence_of_isPullback (K : InfinityCosmos C)
    (sq : IsPullback q g f p) (hp : K.isofibrations p) (hf : IsRepresentableEquivalence f) :
    IsRepresentableEquivalence g := by
  obtain ⟨h, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isPullback K sq hp hf
  exact isRepresentableEquivalence_of_inverse K (g := h) η ε

end LeanFormalizations.InfinityCosmos
