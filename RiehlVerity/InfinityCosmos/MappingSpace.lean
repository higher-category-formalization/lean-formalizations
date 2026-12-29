module

public import RiehlVerity.InfinityCosmos.CommaConstruction
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty
import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Internal mapping spaces in an ∞-cosmos

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 3.4.9 and Proposition 3.4.10, p. 80](https://math.jhu.edu/~eriehl/elements.pdf#page=94).
The mapping space is the comma object on two elements of an object. The diagonal
identifies the terminal object with its square and gives the displayed pullback.
The terminal object has unique 2-cells, so comma 2-cell conservativity implies
the Kan condition of Definition 1.2.26 for each functor space into the mapping space.

The proof uses Mathlib's
[binary product maps and the diagonal](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L57-L104)
and [composition of product maps and lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L126-L169),
as well as [maps to terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L107-L117)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
[Pullback pasting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L159-L176)
and [pullback squares with isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L291-L297)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Right whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L64-L81)
is by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
[Isomorphisms induced by equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L216-L238)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
[The quasi-inverse of an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Equivalence.lean#L615-L639)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
[Transport of the groupoid property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Groupoid.lean#L147-L150)
is by Reid Barton, Kim Morrison and David Wärn (copyright (c) 2018 Reid Barton).
[The Kan complex predicate](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean#L36-L40)
is by Johan Commelin and Joël Riou (copyright (c) 2023 Johan Commelin).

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

section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {T A : D}

/-- An object is discrete if every simplicial functor space into it is Kan
(Elements Definition 1.2.26). -/
@[expose] def IsDiscrete (E : D) : Prop :=
  ∀ X : D, (sHom X E).KanComplex

variable (K : InfinityCosmos D) (hT : IsTerminal T) (x y : T ⟶ A)

/-- The internal mapping space from `x` to `y` is their comma object
(Elements Definition 3.4.9). -/
noncomputable abbrev mappingSpace (_hT : IsTerminal T) (x y : T ⟶ A) : D :=
  comma K x y

/-- Over the terminal object itself, the mapping space is the pullback of
the ordered interval endpoints along `(y, x)` (Elements Definition 3.4.9). -/
theorem mappingSpace_isPullback :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback (hT.from (mappingSpace K hT x y)) (commaToInterval K x y) (prod.lift y x)
      (prod.lift ((K.cotensor Δ[1] A).intervalEndpoint 1) ((K.cotensor Δ[1] A).intervalEndpoint 0)) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have : IsIso (diag T) := by
    refine ⟨prod.fst, ?_, ?_⟩
    · exact prod.lift_fst _ _
    · apply prod.hom_ext
      · simp [diag]
      · exact hT.hom_ext _ _
  have hProjection : hT.from (mappingSpace K hT x y) ≫ diag T = commaProjection K x y := by
    apply prod.hom_ext <;> exact hT.hom_ext _ _
  have hBase : diag T ≫ prod.map y x = prod.lift y x := by
    simp only [diag, prod.lift_map, Category.id_comp]
  have hTerminal : IsPullback (hT.from (mappingSpace K hT x y)) (𝟙 _) (diag T)
      (commaProjection K x y) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, hProjection]⟩
  simpa only [Category.id_comp, hBase] using hTerminal.paste_vert (comma_isPullback K x y)

include K hT in
private theorem terminalTwoCell_isIso (X : D) {a b : of X ⟶ of T} (α : a ⟶ b) :
    IsIso α := by
  have e : a = b := hT.hom_ext a b
  have hα : α = eqToHom e := (terminalTwoCellUnique K hT X a b).uniq α
  rw [hα]
  infer_instance

/-- Every actual simplicial functor space into an internal mapping space is Kan
(Elements Proposition 3.4.10). -/
theorem mappingSpace_functorSpace_kanComplex (X : D) :
    (sHom X (mappingSpace K hT x y)).KanComplex := by
  have hGroupoid : IsGroupoid (of X ⟶ of (mappingSpace K hT x y)) := by
    refine ⟨?_⟩
    intro a b α
    exact comma_twoCellConservativity K x y α
      (terminalTwoCell_isIso K hT X (α ▷ ofHom (commaP0 K x y)))
      (terminalTwoCell_isIso K hT X (α ▷ ofHom (commaP1 K x y)))
  exact (Quasicategories.kanComplex_iff_quasicategory_and_isGroupoid _).mpr
    ⟨K.functorSpaceQuasicategory X _, isGroupoid_of_reflects_iso
      (homFunctor X (mappingSpace K hT x y)).asEquivalence.inverse⟩

/-- Internal mapping spaces are discrete (Elements Proposition 3.4.10). -/
theorem mappingSpace_isDiscrete : IsDiscrete (mappingSpace K hT x y) :=
  mappingSpace_functorSpace_kanComplex K hT x y

end

end LeanFormalizations.InfinityCosmos
