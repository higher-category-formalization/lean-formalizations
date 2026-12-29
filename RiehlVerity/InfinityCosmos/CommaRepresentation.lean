module

public import RiehlVerity.InfinityCosmos.CommaConstruction
public import RiehlVerity.InfinityCosmos.SliceFunctorSpaces

/-!
# Representable comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 3.5.1, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96) and
[Definition 3.5.2, p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97).
The left and right representations are the comma objects for cospans with an identity
leg. The triangular 2-cells use the right unitor to remove that leg. Representability
is equivalence to the corresponding representation in the homotopy 2-category of the
enriched slice over the ordered product.

We use Mathlib's
[binary products and their lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L40-L89)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[bicategorical unitors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L68-L73)
and [whiskering of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L259)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[composition of isomorphisms up to coherence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Tactic/CategoryTheory/BicategoricalComp.lean#L54-L62)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[bicategorical equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L281)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
[Inverse and identity isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L86-L119)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable (K : InfinityCosmos D)
variable {A A' B C X Y : D} (f : B ⟶ A) (g : C ⟶ A) (h : X ⟶ Y)

/-- The actual comma projection viewed as an isofibration over the ordered base. -/
abbrev commaSlice :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    K.Slice (C ⨯ B) :=
  Slice.mk (commaProjection K f g) (isofibration_commaProjection K f g)

/-- The left representation of `h` is the comma object for `h` and the identity of `Y`,
over `Y × X`. -/
abbrev leftRepresentation :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    K.Slice (Y ⨯ X) :=
  commaSlice K h (𝟙 Y)

/-- The right representation of `h` is the comma object for the identity of `Y` and `h`,
over `X × Y`. -/
abbrev rightRepresentation :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    K.Slice (X ⨯ Y) :=
  commaSlice K (𝟙 Y) h

/-- The ordered projection of the left representation, to `Y × X`. -/
abbrev leftRepresentationProjection :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    comma K h (𝟙 Y) ⟶ Y ⨯ X :=
  (leftRepresentation K h).projection

/-- The ordered projection of the right representation, to `X × Y`. -/
abbrev rightRepresentationProjection :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    comma K (𝟙 Y) h ⟶ X ⨯ Y :=
  (rightRepresentation K h).projection

/-- The left representation projects by the ordered pair `(p₁, p₀)`. -/
theorem leftRepresentationProjection_eq_prod_lift :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    leftRepresentationProjection K h = prod.lift (commaP1 K h (𝟙 Y)) (commaP0 K h (𝟙 Y)) :=
  commaProjection_eq_prod_lift K h (𝟙 Y)

/-- The right representation projects by the ordered pair `(p₁, p₀)`. -/
theorem rightRepresentationProjection_eq_prod_lift :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    rightRepresentationProjection K h = prod.lift (commaP1 K (𝟙 Y) h) (commaP0 K (𝟙 Y) h) :=
  commaProjection_eq_prod_lift K (𝟙 Y) h

/-- The triangular 2-cell of the left representation, from `h` after `p₀` to `p₁`. -/
def leftRepresentationCell :
    ofHom (commaP0 K h (𝟙 Y) ≫ h) ⟶ ofHom (commaP1 K h (𝟙 Y)) :=
  commaCell K h (𝟙 Y) ≫ (ρ_ (ofHom (commaP1 K h (𝟙 Y)))).hom

/-- The triangular 2-cell of the right representation, from `p₀` to `h` after `p₁`. -/
def rightRepresentationCell :
    ofHom (commaP0 K (𝟙 Y) h) ⟶ ofHom (commaP1 K (𝟙 Y) h ≫ h) :=
  (ρ_ (ofHom (commaP0 K (𝟙 Y) h))).inv ≫ commaCell K (𝟙 Y) h

/-- The comma projection for `f` and `g` is left represented by `ℓ` if it is
fibered equivalent to the left representation of `ℓ`. -/
def CommaLeftRepresentedBy (ℓ : B ⟶ C) : Prop :=
  Nonempty (Bicategory.Equivalence (of (commaSlice K f g)) (of (leftRepresentation K ℓ)))

/-- The comma projection for `f` and `g` is right represented by `r` if it is
fibered equivalent to the right representation of `r`. -/
def CommaRightRepresentedBy (r : C ⟶ B) : Prop :=
  Nonempty (Bicategory.Equivalence (of (commaSlice K f g)) (of (rightRepresentation K r)))

/-- A comma ∞-category is left representable if some functor left represents it. -/
def CommaLeftRepresentable : Prop :=
  ∃ ℓ : B ⟶ C, CommaLeftRepresentedBy K f g ℓ

/-- A comma ∞-category is right representable if some functor right represents it. -/
def CommaRightRepresentable : Prop :=
  ∃ r : C ⟶ B, CommaRightRepresentedBy K f g r

/-- The left representation of `h` is left represented by `h`. -/
theorem commaLeftRepresentedBy_self : CommaLeftRepresentedBy K h (𝟙 Y) h :=
  ⟨Bicategory.Equivalence.id _⟩

/-- The right representation of `h` is right represented by `h`. -/
theorem commaRightRepresentedBy_self : CommaRightRepresentedBy K (𝟙 Y) h h :=
  ⟨Bicategory.Equivalence.id _⟩

private def compBicategoryEquivalence {L : Type*} [Bicategory L] {a b c : L}
    (e : Bicategory.Equivalence a b) (d : Bicategory.Equivalence b c) :
    Bicategory.Equivalence a c :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (e.unit ≪⊗≫ (e.hom ◁ᵢ d.unit) ▷ᵢ e.inv ≪⊗≫
      Iso.refl ((e.hom ≫ d.hom) ≫ d.inv ≫ e.inv))
    (Iso.refl ((d.inv ≫ e.inv) ≫ e.hom ≫ d.hom) ≪⊗≫
      (d.inv ◁ᵢ e.counit) ▷ᵢ d.hom ≪⊗≫ d.counit)

private theorem nonemptyEquivalence_iff_of_equivalence {L : Type*} [Bicategory L] {a b c : L}
    (e : Bicategory.Equivalence a b) :
    Nonempty (Bicategory.Equivalence a c) ↔ Nonempty (Bicategory.Equivalence b c) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨compBicategoryEquivalence
      (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm) d⟩
  · rintro ⟨d⟩
    exact ⟨compBicategoryEquivalence e d⟩

variable (f' : B ⟶ A') (g' : C ⟶ A')

/-- A fibered equivalence of comma projections preserves the left representing functor. -/
theorem commaLeftRepresentedBy_iff_of_fiberedEquivalence (ℓ : B ⟶ C)
    (e : Bicategory.Equivalence (of (commaSlice K f g)) (of (commaSlice K f' g'))) :
    CommaLeftRepresentedBy K f g ℓ ↔ CommaLeftRepresentedBy K f' g' ℓ :=
  nonemptyEquivalence_iff_of_equivalence e

/-- A fibered equivalence of comma projections preserves the right representing functor. -/
theorem commaRightRepresentedBy_iff_of_fiberedEquivalence (r : C ⟶ B)
    (e : Bicategory.Equivalence (of (commaSlice K f g)) (of (commaSlice K f' g'))) :
    CommaRightRepresentedBy K f g r ↔ CommaRightRepresentedBy K f' g' r :=
  nonemptyEquivalence_iff_of_equivalence e

/-- Left representability is invariant under fibered equivalence of comma projections. -/
theorem commaLeftRepresentable_iff_of_fiberedEquivalence
    (e : Bicategory.Equivalence (of (commaSlice K f g)) (of (commaSlice K f' g'))) :
    CommaLeftRepresentable K f g ↔ CommaLeftRepresentable K f' g' :=
  exists_congr fun ℓ ↦ commaLeftRepresentedBy_iff_of_fiberedEquivalence K f g f' g' ℓ e

/-- Right representability is invariant under fibered equivalence of comma projections. -/
theorem commaRightRepresentable_iff_of_fiberedEquivalence
    (e : Bicategory.Equivalence (of (commaSlice K f g)) (of (commaSlice K f' g'))) :
    CommaRightRepresentable K f g ↔ CommaRightRepresentable K f' g' :=
  exists_congr fun r ↦ commaRightRepresentedBy_iff_of_fiberedEquivalence K f g f' g' r e

end

end LeanFormalizations.InfinityCosmos
