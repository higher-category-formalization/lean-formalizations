module

public import LeanFormalizations.CategoryTheory.CoproductSwitchRefinement
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Coproduct closure needs only coproducts of the indicated shape

[HTT Definition A.1.2.2, printed pp. 789–790](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=807)
specifies pushout, transfinite-composition and retract closure. The coproduct step below
uses only the first two, in Mathlib's well-order-continuous formulation. It includes
empty and infinite families. There is no claim here about the converse comparison with
HTT's limit-stage formulation, or about lifting-property generation.

This supplies the general Shared API requested in [Hub #1841, part 2](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1841).
The Book consumer is `Chapter3/MarkedCofibrations.lean`; the refinement here assembles
one-switch columns and retains arbitrary chosen mixed coproducts.
-/

public section
open CategoryTheory Limits MorphismProperty
universe w v u
namespace LeanFormalizations.CoproductSwitch
variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- Stability under `I`-indexed coproducts, requiring only coproducts of shape `I`.
In particular no other pushouts need to exist in the target category. -/
theorem stableOfShape [W.IsStableUnderCobaseChange] [IsStableUnderTransfiniteComposition.{w} W]
    (I : Type w) [HasCoproductsOfShape I C] : W.IsStableUnderCoproductsOfShape I := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let _ : WellFoundedLT I := ⟨WellOrderingRel.isWellOrder.wf.apply⟩
  let _ : OrderBot (WithTop I) := WellFoundedLT.toOrderBot _
  let _ : SuccOrder (WithTop I) := SuccOrder.ofLinearWellFoundedLT _
  constructor
  intro A B x y hx hy τ hτ m hm
  let c (k : WithTop I) := colimit.cocone ((sweep τ).obj k)
  let hc (k : WithTop I) : IsColimit (c k) := colimit.isColimit _
  exact W.transfiniteCompositionsOfShape_le (WithTop I) _ ⟨refinementIn τ c hc hx hy m hm W hτ⟩

/-- All coproducts in the same universe as the assumed transfinite closure. -/
theorem stable [W.IsStableUnderCobaseChange] [IsStableUnderTransfiniteComposition.{w} W]
    [HasCoproducts.{w} C] : IsStableUnderCoproducts.{w} W := ⟨fun I ↦ stableOfShape W I⟩

/-- A consumer's redundant coproduct clause may be dropped without adding a second
weak-saturation class to the shared API. -/
theorem dropCoproducts [HasCoproducts.{w} C] :
    (W.IsStableUnderCobaseChange ∧ IsStableUnderTransfiniteComposition.{w} W ∧
      IsStableUnderCoproducts.{w} W ∧ W.IsStableUnderRetracts) ↔
      W.IsStableUnderCobaseChange ∧ IsStableUnderTransfiniteComposition.{w} W ∧ W.IsStableUnderRetracts := by
  refine ⟨fun ⟨a,b,_,d⟩ ↦ ⟨a,b,d⟩, fun ⟨a,b,d⟩ ↦ ⟨a,b,stable W,d⟩⟩

end LeanFormalizations.CoproductSwitch
