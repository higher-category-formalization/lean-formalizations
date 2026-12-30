module

public import RiehlVerity.InfinityCosmos.BasedElements
public import RiehlVerity.InfinityCosmos.SpanGluing
public import RiehlVerity.InfinityCosmos.TerminalCones
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction

/-!
# Loops and suspension of a pointed ∞-category

[Elements, Definition 4.4.3](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=133).
Keep the two representatives at a common zero. The loops diagram doubles
the point at its target. The suspension diagram doubles the copoint at its
source. Each universal property concerns only the indicated family.

Mathlib [adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
[lifts and their whiskerings](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean)
by Yuma Mizuno (copyright 2023 Yuma Mizuno),
[arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean)
by Markus Himmel (copyright 2020 Markus Himmel),
[horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean)
by Joël Riou and Nick Ward (copyright 2025 Joël Riou), and
[pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits Bicategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.LoopsSuspension

open HomotopyTwoCategory BasedElements

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {T : C} (hT : IsTerminal T) (A : C)

/-- The two chosen arrow families represent the specified counit and unit. -/
structure Presentation where
  zero : T ⟶ A
  initial : Bicategory.Adjunction (ofHom zero) (ofHom (hT.from A))
  terminal : Bicategory.Adjunction (ofHom (hT.from A)) (ofHom zero)
  point : A ⟶ (K.cotensor Δ[1] A).obj
  copoint : A ⟶ (K.cotensor Δ[1] A).obj
  point_eq : Arrow.mk (ofHom point ◁ (K.cotensor Δ[1] A).genericArrow) =
    Arrow.mk initial.counit
  copoint_eq : Arrow.mk (ofHom copoint ◁ (K.cotensor Δ[1] A).genericArrow) =
    Arrow.mk terminal.unit

theorem pointed_iff : IsPointed hT A ↔ Nonempty (Presentation K hT A) := by
  constructor
  · rintro ⟨z, ⟨a⟩, ⟨b⟩⟩
    obtain ⟨r, hr⟩ := exists_genericArrowPasting_obj K A A a.counit
    obtain ⟨s, hs⟩ := exists_genericArrowPasting_obj K A A b.unit
    exact ⟨⟨z, a, b, r, s, hr, hs⟩⟩
  · rintro ⟨P⟩
    exact ⟨ofHom P.zero, ⟨P.initial⟩, ⟨P.terminal⟩⟩

variable {K hT A} (P : Presentation K hT A)

local notation "I" => K.cotensor Δ[1] A
local notation "R" => K.cotensor Λ[2, 2] A
local notation "S" => K.cotensor Λ[2, 0] A

theorem endpoints :
    P.point ≫ (I).intervalEndpoint 0 = hT.from A ≫ P.zero ∧
    P.point ≫ (I).intervalEndpoint 1 = 𝟙 A ∧
    P.copoint ≫ (I).intervalEndpoint 0 = 𝟙 A ∧
    P.copoint ≫ (I).intervalEndpoint 1 = hT.from A ≫ P.zero :=
  ⟨congrArg Arrow.left P.point_eq, congrArg Arrow.right P.point_eq,
    congrArg Arrow.left P.copoint_eq, congrArg Arrow.right P.copoint_eq⟩

/-- The family of cospans zero → a ← zero. -/
def loopDiagram : A ⟶ (R).obj := (SpanGluing.cospan K A).lift P.point P.point rfl

/-- The family of spans zero ← a → zero. -/
def suspensionDiagram : A ⟶ (S).obj := (SpanGluing.span K A).lift P.copoint P.copoint rfl

theorem restrictions :
    loopDiagram P ≫ (R).restrict (I) horn₂₂.ι₀₂ = P.point ∧
    loopDiagram P ≫ (R).restrict (I) horn₂₂.ι₁₂ = P.point ∧
    suspensionDiagram P ≫ (S).restrict (I) horn₂₀.ι₀₁ = P.copoint ∧
    suspensionDiagram P ≫ (S).restrict (I) horn₂₀.ι₀₂ = P.copoint :=
  ⟨(SpanGluing.cospan K A).lift_fst _ _ rfl, (SpanGluing.cospan K A).lift_snd _ _ rfl,
    (SpanGluing.span K A).lift_fst _ _ rfl, (SpanGluing.span K A).lift_snd _ _ rfl⟩

local notation "Δᵣ" => DiagramLimits.constant K Λ[2, 2] A
local notation "Δₛ" => DiagramLimits.constant K Λ[2, 0] A

/-- Loops with a specified cone over the family of cospans. -/
@[expose] def IsLoops (Ω : A ⟶ A) (ε : ofHom Ω ≫ Δᵣ ⟶ ofHom (loopDiagram P)) : Prop :=
  DiagramLimits.IsLimit K Λ[2, 2] A (ofHom (loopDiagram P)) (ofHom Ω) ε

/-- Suspension with a specified cocone under the family of spans. -/
@[expose] def IsSuspension (σ : A ⟶ A) (η : ofHom (suspensionDiagram P) ⟶ ofHom σ ≫ Δₛ) : Prop :=
  DiagramLimits.IsColimit K Λ[2, 0] A (ofHom (suspensionDiagram P)) (ofHom σ) η

@[expose] def AdmitsLoops : Prop := ∃ Ω ε, IsLoops P Ω ε

@[expose] def AdmitsSuspensions : Prop := ∃ σ η, IsSuspension P σ η

/-- The cone object is taken over the full parameter A. -/
theorem loops_iff :
    AdmitsLoops P ↔
      (CommaRightSection.commaOver K (R).diagonal (loopDiagram P)).HasFiberedTerminal :=
  DiagramLimits.hasLimit_iff_fiberedTerminal K _ A _

theorem suspensions_iff :
    AdmitsSuspensions P ↔
      (CommaLeftSection.commaOver K (S).diagonal (suspensionDiagram P)).HasFiberedInitial :=
  DiagramLimits.hasColimit_iff_fiberedInitial K _ A _

variable {P} {X : C}

/-- Evaluate the *given* loops cone on any family of objects. -/
theorem IsLoops.restrict {Ω : A ⟶ A} {ε} (h : IsLoops P Ω ε) (x : X ⟶ A) :
    DiagramLimits.IsLimit K Λ[2, 2] A (ofHom (x ≫ loopDiagram P)) (ofHom (x ≫ Ω))
      ((RightLift.mk (ofHom Ω) ε).whisker (ofHom x)).counit :=
  ⟨AbsoluteLifting.restrictRight h.some (ofHom x)⟩

/-- Evaluate the *given* suspension cocone on any family of objects. -/
theorem IsSuspension.restrict {σ : A ⟶ A} {η} (h : IsSuspension P σ η) (x : X ⟶ A) :
    DiagramLimits.IsColimit K Λ[2, 0] A (ofHom (x ≫ suspensionDiagram P)) (ofHom (x ≫ σ))
      ((LeftLift.mk (ofHom σ) η).whisker (ofHom x)).unit :=
  ⟨AbsoluteLifting.restrictLeft h.some (ofHom x)⟩

end
end LeanFormalizations.InfinityCosmos.LoopsSuspension
