module

import RiehlVerity.InfinityCosmos.LoopsSuspension

open CategoryTheory Limits Bicategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.LoopsSuspensionTests

open HomotopyTwoCategory LoopsSuspension

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
    {T A X : C} {hT : IsTerminal T} (P : Presentation K hT A)

theorem based (t : T ⟶ A) (ht : IsTerminalElement hT (ofHom t)) :
    Nonempty (Presentation K hT (comma K t (𝟙 A))) :=
  (pointed_iff K _ _).mp (BasedElements.pointed K hT t ht)

local notation "I" => K.cotensor Δ[1] A
local notation "R" => K.cotensor Λ[2, 2] A
local notation "S" => K.cotensor Λ[2, 0] A

theorem pinned (x : X ⟶ A) :
    (x ≫ loopDiagram P) ≫ (R).restrict (I) horn₂₂.ι₀₂ ≫ (I).intervalEndpoint 0 =
      hT.from X ≫ P.zero ∧
    (x ≫ loopDiagram P) ≫ (R).restrict (I) horn₂₂.ι₁₂ ≫ (I).intervalEndpoint 1 = x ∧
    (x ≫ suspensionDiagram P) ≫ (S).restrict (I) horn₂₀.ι₀₁ ≫ (I).intervalEndpoint 0 = x ∧
    (x ≫ suspensionDiagram P) ≫ (S).restrict (I) horn₂₀.ι₀₂ ≫ (I).intervalEndpoint 1 =
      hT.from X ≫ P.zero := by
  obtain ⟨a, b, c, d⟩ := restrictions P
  obtain ⟨e, f, g, h⟩ := endpoints P
  have zero : x ≫ hT.from A = hT.from X := hT.hom_ext _ _
  simp only [Category.assoc, ← Category.assoc (loopDiagram P),
    ← Category.assoc (suspensionDiagram P), a, b, c, d, e, f, g, h,
    Category.comp_id, ← Category.assoc x (hT.from A), zero, and_self]

theorem pullbacks (h : DiagramLimits.HasLimitsOfShape K Λ[2, 2] A) :
    AdmitsLoops P :=
  (DiagramLimits.hasLimitsOfShape_iff K _ A).mp h (of A) (ofHom (loopDiagram P))

theorem pushouts (h : DiagramLimits.HasColimitsOfShape K Λ[2, 0] A) :
    AdmitsSuspensions P :=
  (DiagramLimits.hasColimitsOfShape_iff K _ A).mp h (of A) (ofHom (suspensionDiagram P))

theorem loops (x : X ⟶ A)
    (h : (CommaRightSection.commaOver K (R).diagonal (loopDiagram P)).HasFiberedTerminal) :
    ∃ Ω : A ⟶ A, ∃ ε, DiagramLimits.IsLimit K Λ[2, 2] A
      (ofHom (x ≫ loopDiagram P)) (ofHom (x ≫ Ω)) ε := by
  obtain ⟨Ω, ε, hΩ⟩ := (loops_iff P).mpr h
  exact ⟨Ω, _, hΩ.restrict x⟩

theorem suspension (x : X ⟶ A)
    (h : (CommaLeftSection.commaOver K (S).diagonal (suspensionDiagram P)).HasFiberedInitial) :
    ∃ σ : A ⟶ A, ∃ η, DiagramLimits.IsColimit K Λ[2, 0] A
      (ofHom (x ≫ suspensionDiagram P)) (ofHom (x ≫ σ)) η := by
  obtain ⟨σ, η, hσ⟩ := (suspensions_iff P).mpr h
  exact ⟨σ, _, hσ.restrict x⟩

end LeanFormalizations.InfinityCosmos.LoopsSuspensionTests
