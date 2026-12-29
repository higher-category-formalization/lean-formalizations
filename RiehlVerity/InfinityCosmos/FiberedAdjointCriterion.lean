module

public import RiehlVerity.InfinityCosmos.CommaRightSection
public import RiehlVerity.InfinityCosmos.CommaLeftSection

/-!
# Adjoint functors from terminal and initial elements over the target

[Elements, Proposition 4.1.6](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=118), p. 104.
The enriched slice remembers a single section and its adjunction over A.
Project that very section onto B. The comma cell along it supplies the
counit or unit, as an equality of arrows with the endpoints transported.

Mathlib's [bicategorical adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
are by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
and [arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020 Markus Himmel). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.FiberedAdjointCriterion

open HomotopyTwoCategory AbsoluteLiftingAdjunction

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {A B : D} (f : B ⟶ A)

local notation "R" => CommaRightSection.commaOver K f (𝟙 A)
local notation "L" => CommaLeftSection.commaOver K f (𝟙 A)

/-- A chosen terminal section supplies the right adjoint and its counit. -/
theorem fromTerminal {i : of (Slice.identity K A) ⟶ of R}
    (t : Bicategory.Adjunction (ofHom (R).toIdentity) i) :
    let s := (CommaRightSection.ofFibered K f (𝟙 A) t).right
    ∃ a : Bicategory.Adjunction (ofHom f) (s ≫ ofHom (commaP0 K f (𝟙 A))),
      Arrow.mk a.counit = Arrow.mk (s ◁ commaCell K f (𝟙 A)) := by
  obtain ⟨ε, h, H⟩ := CommaRightSection.strict_absolute K f (𝟙 A)
    (CommaRightSection.ofFibered K f (𝟙 A) t)
  obtain ⟨a, ha⟩ := (counit_iff_isAbsoluteRightLift (f := ofHom f) ε).mpr H
  exact ⟨a, (congrArg Arrow.mk ha).trans h⟩

/-- A chosen initial section supplies the left adjoint and its unit. -/
theorem fromInitial {i : of (Slice.identity K A) ⟶ of L}
    (t : Bicategory.Adjunction i (ofHom (L).toIdentity)) :
    let s := (CommaLeftSection.ofFibered K f (𝟙 A) t).left
    ∃ a : Bicategory.Adjunction (s ≫ ofHom (commaP1 K (𝟙 A) f)) (ofHom f),
      Arrow.mk a.unit = Arrow.mk (s ◁ commaCell K (𝟙 A) f) := by
  obtain ⟨η, h, H⟩ := CommaLeftSection.strict_absolute K f (𝟙 A)
    (CommaLeftSection.ofFibered K f (𝟙 A) t)
  obtain ⟨a, ha⟩ := (unit_iff_isAbsoluteLeftLift (r := ofHom f) η).mpr H
  exact ⟨a, (congrArg Arrow.mk ha).trans h⟩

/-- Elements 4.1.6, right adjoint criterion over A. -/
theorem right_iff :
    (∃ u : A ⟶ B, Nonempty (Bicategory.Adjunction (ofHom f) (ofHom u))) ↔
    (R).HasFiberedTerminal := by
  constructor
  · rintro ⟨u, hu⟩
    exact (CommaRightSection.representable_iff_fiberedTerminal K f (𝟙 A)).mp
      ⟨u, (adjunction_iff_commaEquivalence K f u).mp hu⟩
  · rintro ⟨i, ⟨t⟩⟩
    obtain ⟨a, _⟩ := fromTerminal K f t
    exact ⟨(show Slice.identity K A ⟶ R from i).left ≫ commaP0 K f (𝟙 A), ⟨a⟩⟩

/-- Elements 4.1.6, left adjoint criterion over A. -/
theorem left_iff :
    (∃ l : A ⟶ B, Nonempty (Bicategory.Adjunction (ofHom l) (ofHom f))) ↔
    (L).HasFiberedInitial := by
  constructor
  · rintro ⟨l, ⟨a⟩⟩
    exact (CommaLeftSection.representable_iff_fiberedInitial K f (𝟙 A)).mp
      ⟨l, (commaLeftRepresentedBy_iff_exists_isAbsKan K f (𝟙 A) l).mpr
        ⟨a.unit, ⟨a.isAbsoluteLeftKanLift⟩⟩⟩
  · rintro ⟨i, ⟨t⟩⟩
    obtain ⟨a, _⟩ := fromInitial K f t
    exact ⟨(show Slice.identity K A ⟶ L from i).left ≫ commaP1 K (𝟙 A) f, ⟨a⟩⟩

end LeanFormalizations.InfinityCosmos.FiberedAdjointCriterion
