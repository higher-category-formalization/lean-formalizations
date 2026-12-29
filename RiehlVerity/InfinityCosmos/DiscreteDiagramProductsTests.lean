module

import RiehlVerity.InfinityCosmos.DiscreteDiagramProducts

open CategoryTheory CategoryTheory.Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.DiscreteDiagramProductsTests

open InfinityCosmos HomotopyTwoCategory DiagramLimits DiscreteDiagramProducts

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (A X : C)

section Empty

local notation "W" => weight PEmpty

def emptyProduct {r : diagrams K W A ⟶ of A}
    (a : Bicategory.Adjunction (constant K W A) r) (d : of X ⟶ diagrams K W A) :
    IsTerminal (d ≫ r) := by
  let e := productEquiv K PEmpty A X a d
  refine IsTerminal.ofUniqueHom (fun x ↦ (e x).symm (fun j ↦ j.elim)) ?_
  intro x m
  exact (e x).eq_symm_apply.mpr (funext fun j ↦ j.elim)

def emptyCoproduct {l : diagrams K W A ⟶ of A}
    (a : Bicategory.Adjunction l (constant K W A)) (d : of X ⟶ diagrams K W A) :
    IsInitial (d ≫ l) := by
  let e := coproductEquiv K PEmpty A X a d
  refine IsInitial.ofUniqueHom (fun x ↦ (e x).symm (fun j ↦ j.elim)) ?_
  intro x m
  exact (e x).eq_symm_apply.mpr (funext fun j ↦ j.elim)

end Empty

/-- Two independently specified arrows are the projections of the same diagram. -/
theorem pair (x y : of X ⟶ of A) :
    ∃ d : of X ⟶ diagrams K (weight (ULift.{v} Bool)) A,
      d ≫ ofHom (proj K _ A (ULift.up false)) = x ∧
      d ≫ ofHom (proj K _ A (ULift.up true)) = y := by
  obtain ⟨d, hd⟩ := (objects K (ULift.{v} Bool) A X).surjective
    (fun j ↦ if j.down then y else x)
  exact ⟨d, congrFun hd ⟨false⟩, congrFun hd ⟨true⟩⟩

theorem atTerminal (J : Type v) (p : DiagramLimits.HasLimitsOfShape K (weight J) A)
    (q : DiagramLimits.HasColimitsOfShape K (weight J) A) :
    let : Enriched.HasConicalTerminal SSet.{v} C := K.terminal
    ∀ f : J → (sHom (⊤_ C) A).HomotopyCategory, HasProduct f ∧ HasCoproduct f := by
  let : Enriched.HasConicalTerminal SSet.{v} C := K.terminal
  let := (descent K J A).1 p
  let := (descent K J A).2 q
  intro _ f
  exact ⟨inferInstance, inferInstance⟩

end

end LeanFormalizations.DiscreteDiagramProductsTests
