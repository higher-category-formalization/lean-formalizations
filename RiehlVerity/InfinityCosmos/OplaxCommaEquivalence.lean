module

public import RiehlVerity.InfinityCosmos.CommaRectification

/-!
# Equivalences induced by oplax maps of cospans

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Exercise 3.4.iv, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96).
Rectify the pseudocommutative cospan map by Exercise 3.4.iii.
[Proposition 3.4.5](https://math.jhu.edu/~eriehl/elements.pdf#page=91) gives equivalences
for the strict rectification and the target change, so the map of
[Observation 3.4.8](https://math.jhu.edu/~eriehl/elements.pdf#page=94) is an equivalence
by cancellation. The two legs of the induced map give a strict square over the ordered
product map `r × q`.

The proof uses Mathlib's
[whiskering of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L259)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[composition of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L130-L136)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison),
[functoriality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L40-L49)
by Tim Baumann, Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison),
[composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L119-L121)
and [cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L387-L389)
of morphism properties by Andrew Yang, Joël Riou and Aras Ergus
(copyright (c) 2022 Andrew Yang),
[associativity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Basic.lean#L228-L241)
by Stephen Morgan, Kim Morrison, Johannes Hölzl and Reid Barton
(copyright (c) 2017 Kim Morrison), and
[binary product extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L76-L80),
[projection formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L96-L104)
and [product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L126-L156)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable (K : InfinityCosmos D)

private theorem representableEquivalence_of_iso (K : InfinityCosmos D) {X Y : D} {k l : X ⟶ Y}
    (i : ofHom k ≅ ofHom l) (hk : IsRepresentableEquivalence k) :
    IsRepresentableEquivalence l := by
  obtain ⟨m, ⟨η⟩, ⟨ε⟩⟩ := (isRepresentableEquivalence_iff_exists_inverse K k).1 hk
  exact (isRepresentableEquivalence_iff_exists_inverse K l).2
    ⟨m, ⟨η.trans (i ▷ᵢ m)⟩, ⟨(m ◁ᵢ i.symm).trans ε⟩⟩

private theorem representableEquivalence_comp {X Y Z : D} {k : X ⟶ Y} {l : Y ⟶ Z}
    (hk : IsRepresentableEquivalence k) (hl : IsRepresentableEquivalence l) :
    IsRepresentableEquivalence (k ≫ l) := by
  intro T
  rw [(eCoyoneda SSet.{v} T).map_comp]
  exact SSet.categoricalEquivalences.comp_mem _ _ (hk T) (hl T)

variable {A B C A' B' C' : D} (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
variable (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C')
variable (β : ofHom q ≫ ofHom f' ≅ ofHom f ≫ ofHom p)
variable (γ : ofHom g ≫ ofHom p ≅ ofHom r ≫ ofHom g')

local notation "chosen" => oplaxCommaMap K f g f' g' p q r β.hom γ.hom
local notation "induced" => (@id (comma K f g ⟶ comma K f' g') (CommaMap.hom chosen))
local notation "leftLeg" => (ofHom (commaP0 K f g) ≫ ofHom q)
local notation "rightLeg" => (ofHom (commaP1 K f g) ≫ ofHom r)

/-- The chosen map of comma ∞-categories for a pseudocommutative map of cospans
with representable-equivalence components is a representable equivalence. -/
theorem isRepresentableEquivalence_oplaxCommaMap
    (hp : IsRepresentableEquivalence p) (hq : IsRepresentableEquivalence q)
    (hr : IsRepresentableEquivalence r) : IsRepresentableEquivalence induced := by
  obtain ⟨hsf, hsg, _, _, _, hpStar, hChange, q', r', hf, hg, i, j, _, _, e, _, _⟩ :=
    exists_commaRectification K f g f' g' p q r β γ
  have hStrict := isRepresentableEquivalence_commaMap K f g _ _ r' (p ≫ 𝟙 A') q' hg hf
    (representableEquivalence_of_iso K j (representableEquivalence_comp hr hsg))
    (hpStar.symm ▸ hp)
    (representableEquivalence_of_iso K i (representableEquivalence_comp hq hsf))
  have hComposite : IsRepresentableEquivalence (induced ≫ _) :=
    representableEquivalence_of_iso K e.symm hStrict
  intro T
  let F := eCoyoneda SSet.{v} T
  apply SSet.categoricalEquivalences.of_postcomp (F.map induced) _ (hChange T)
  rw [← F.map_comp]
  exact hComposite T

/-- Every map realizing the pasted cell of the same pseudocommutative cospan map
is a representable equivalence. -/
theorem isRepresentableEquivalence_of_oplaxCommaPastedCell
    (hp : IsRepresentableEquivalence p) (hq : IsRepresentableEquivalence q)
    (hr : IsRepresentableEquivalence r) (a : CommaMap K f' g' leftLeg rightLeg)
    (ha : commaPastedCell K f' g' leftLeg rightLeg a =
      oplaxCommaCell K f g f' g' p q r β.hom γ.hom) :
    IsRepresentableEquivalence (show comma K f g ⟶ comma K f' g' from a.hom) := by
  obtain ⟨i, _, _⟩ := (commaFiberedIso_oplaxCommaMap_iff K f g f' g' p q r β.hom γ.hom a).2 ha
  exact representableEquivalence_of_iso K i.symm
    (isRepresentableEquivalence_oplaxCommaMap K f g f' g' p q r β γ hp hq hr)

/-- The chosen map commutes strictly with the domain projections. -/
theorem oplaxCommaMap_fac₀ : induced ≫ commaP0 K f' g' = commaP0 K f g ≫ q :=
  (chosen).fac₀

/-- The chosen map commutes strictly with the codomain projections. -/
theorem oplaxCommaMap_fac₁ : induced ≫ commaP1 K f' g' = commaP1 K f g ≫ r :=
  (chosen).fac₁

/-- The chosen map is an equivalence over the equivalence `r × q`, with a strict
square between the two comma projections in the order `(p₁, p₀)`. -/
theorem oplaxCommaMap_equivalenceOver
    (hp : IsRepresentableEquivalence p) (hq : IsRepresentableEquivalence q)
    (hr : IsRepresentableEquivalence r) :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    IsRepresentableEquivalence induced ∧ IsRepresentableEquivalence (prod.map r q) ∧
      induced ≫ commaProjection K f' g' = commaProjection K f g ≫ prod.map r q := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  refine ⟨isRepresentableEquivalence_oplaxCommaMap K f g f' g' p q r β γ hp hq hr,
    isRepresentableEquivalence_prodMap K hr hq, ?_⟩
  rw [commaProjection_eq_prod_lift K f g, commaProjection_eq_prod_lift K f' g']
  apply prod.hom_ext
  · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc]
    exact oplaxCommaMap_fac₁ K f g f' g' p q r β γ
  · rw [Category.assoc, Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc]
    exact oplaxCommaMap_fac₀ K f g f' g' p q r β γ

end LeanFormalizations.InfinityCosmos
