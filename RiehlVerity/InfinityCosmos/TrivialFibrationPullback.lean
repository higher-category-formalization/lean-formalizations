module

public import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
public import LeanFormalizations.InfinityCosmos.Basic
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Representables and pullbacks of trivial fibrations

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Lemma 1.2.14, p. 20](https://math.jhu.edu/~eriehl/elements.pdf#page=34).
An isofibration that is a representable equivalence induces a trivial fibration
on every simplicial representable, in the sense of Definition 1.1.25 and
Proposition 1.1.28. A pullback along an isofibration is conical, so each
representable carries the given square to a simplicial pullback. The right
lifting property against all monomorphisms passes to its base change, giving
the representable equivalence used for the projection in Lemma 1.2.19.

The proof uses Mathlib's
[enriched representable](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
by Joël Riou (copyright (c) 2024 Joël Riou).
[Conical pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalPullbacks.lean#L25-L28)
and [preservation of conical limits by representables](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L51-L58)
are by Jon Eugster, Dagur Asgeirsson and Emily Riehl (copyright (c) 2025 Jon Eugster).
[Flipping a pullback square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L357-L358)
and [mapping a preserved pullback square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L793-L802)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
The [monomorphism property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L437-L438)
is by Andrew Yang (copyright (c) 2022 Andrew Yang).
The [right lifting property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L38-L41)
and [its stability under base change](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L66-L70)
are by Jack McKoen and Joël Riou (copyright (c) 2024 Jack McKoen).
The [base change interface](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L105-L109)
and [its `of_isPullback` alias](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L162)
are by Andrew Yang and Joël Riou (copyright (c) 2022 Andrew Yang).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits MorphismProperty
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Every simplicial representable sends a trivial fibration to a map lifting
against all simplicial monomorphisms. -/
theorem representable_rlp_monomorphisms_of_trivialFibration (K : InfinityCosmos C)
    {E B : C} {p : E ⟶ B} (hp : K.isofibrations p) (he : IsRepresentableEquivalence p)
    (X : C) : (monomorphisms SSet.{v}).rlp ((eCoyoneda SSet.{v} X).map p) := by
  let : SSet.Quasicategory ((eCoyoneda SSet.{v} X).obj B) := K.functorSpaceQuasicategory X B
  rw [← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨SSet.categoricalFibrations_of_quasicategoryIsofibrations
    (K.representable_isofibration X hp), he X⟩

/-- A pullback of a trivial fibration along any morphism is a trivial fibration. -/
theorem trivialFibration_of_isPullback (K : InfinityCosmos C)
    {P A E B : C} {q : P ⟶ A} {g : P ⟶ E} {f : A ⟶ B} {p : E ⟶ B}
    (sq : IsPullback q g f p) (hp : K.isofibrations p) (he : IsRepresentableEquivalence p) :
    K.isofibrations q ∧ IsRepresentableEquivalence q := by
  refine ⟨K.isofibration_of_isPullback sq.flip hp, ?_⟩
  intro X
  let : HasConicalPullback SSet.{v} p f := K.pullback p f hp
  have hsq := (eCoyoneda SSet.{v} X).map_isPullback sq.flip
  exact SSet.categoricalEquivalence_of_rlp_monomorphisms <|
    (monomorphisms SSet.{v}).rlp.of_isPullback hsq
      (K.representable_rlp_monomorphisms_of_trivialFibration hp he X)

end LeanFormalizations.InfinityCosmos
