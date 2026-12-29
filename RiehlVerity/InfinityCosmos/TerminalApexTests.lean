module

import RiehlVerity.InfinityCosmos.TerminalApex

open CategoryTheory Limits Bicategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.TerminalApexTests

open HomotopyTwoCategory TerminalApex DiscreteDiagramProducts DiagramLimits

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) {A T : C} (hT : IsTerminal T) (t : T ⟶ A)
    (ht : IsTerminalElement hT (ofHom t))

local notation "I" => K.cotensor Δ[1] A
local notation "R" => K.cotensor Λ[2, 2] A
local notation "P" => K.cotensor (weight (ULift Bool)) A

include ht

theorem section_edges :
    ∃ s : (P).obj ⟶ (R).obj,
      s ≫ (R).restrict (I) horn₂₂.ι₀₂ ≫ (I).intervalEndpoint 0 =
        proj K (ULift Bool) A ⟨false⟩ ∧
      s ≫ (R).restrict (I) horn₂₂.ι₁₂ ≫ (I).intervalEndpoint 0 =
        proj K (ULift Bool) A ⟨true⟩ ∧
      s ≫ (R).restrict (I) horn₂₂.ι₁₂ ≫ (I).intervalEndpoint 1 = hT.from _ ≫ t ∧
      Nonempty (Bicategory.Adjunction (ofHom (sources K A)) (ofHom s)) := by
  obtain ⟨s, e, k⟩ := section_exists K hT t ht
  have w (i : ULift.{v} Bool) := congrArg (· ≫ proj K (ULift Bool) A i) e
  simp only [Category.assoc, sources_proj, Category.id_comp] at w
  exact ⟨s, w ⟨false⟩, w ⟨true⟩, by rw [← (SpanGluing.cospan K A).w, k],
    adjunction K hT t ht s e k⟩

theorem components {b : diagrams K Λ[2, 2] A ⟶ of A}
    (a : Bicategory.Adjunction (constant K Λ[2, 2] A) b) :
    ∃ s : (P).obj ⟶ (R).obj, ∀ (X : C) (x y : of X ⟶ of A),
      ∃ z : of X ⟶ of (P).obj, ∀ k : of X ⟶ of A,
        Nonempty ((k ⟶ z ≫ ofHom s ≫ b) ≃ ((k ⟶ x) × (k ⟶ y))) := by
  obtain ⟨s, e, h⟩ := section_exists K hT t ht
  obtain ⟨p⟩ := productAdjunction K hT t ht e h a
  refine ⟨s, fun X x y ↦ ?_⟩
  obtain ⟨z, hz⟩ := (objects K (ULift Bool) A X).surjective
    (fun i ↦ if i.down then y else x)
  refine ⟨z, fun k ↦ ⟨(productEquiv K (ULift Bool) A X p z k).trans ?_⟩⟩
  change (∀ i, k ⟶ (productProjectionFunctor (fan K (ULift Bool) A) X).obj z i) ≃ _
  rw [hz]
  exact ⟨fun f ↦ (f ⟨false⟩, f ⟨true⟩),
    fun m i ↦ match i with | ⟨false⟩ => m.1 | ⟨true⟩ => m.2,
    fun _ ↦ funext fun ⟨i⟩ ↦ by cases i <;> rfl, fun _ ↦ rfl⟩

theorem onHoms (h : HasLimitsOfShape K Λ[2, 2] A) (X : C) :
    HasProductsOfShape (ULift.{v} Bool) (sHom X A).HomotopyCategory :=
  homProducts K _ A X (binaryProducts K hT t ht h)

end LeanFormalizations.InfinityCosmos.TerminalApexTests
