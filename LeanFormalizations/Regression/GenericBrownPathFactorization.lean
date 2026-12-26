module

import LeanFormalizations.CategoryTheory.GenericBrownPathFactorization
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! Ordinary-import controls for the actual chosen path factorization in
Type: the moving Boolean swap and the noninvertible collapse, with the
same strict path, section and endpoint pullback equations. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

noncomputable section

namespace LeanFormalizations.RVBrownPath

namespace Moving

/-- Actual Type category controls: all arrows are fibrations, and the
weak arrows are exactly isomorphisms. The supplied path factorization
is identity followed by the actual diagonal. -/
private def build (f : Bool ⟶ Bool) :
    PathFactorization (isomorphisms (Type)) (⊤ : MorphismProperty (Type))
      f (𝟙 Bool) (prod.lift (𝟙 Bool) (𝟙 Bool)) :=
  ofPath (isomorphisms (Type)) (⊤ : MorphismProperty (Type))
    (fun X => top_apply (terminal.from X))
    (fun _ _ _ => inferInstance) f (𝟙 Bool)
    (prod.lift (𝟙 Bool) (𝟙 Bool)) (by simp) (by infer_instance) (top_apply _)

private def boolSwap : Bool ≃ Bool where
  toFun x := !x
  invFun x := !x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

private abbrev swap : Bool ⟶ Bool := boolSwap.toIso.hom
private abbrev collapse : Bool ⟶ Bool := TypeCat.ofHom (fun _ : Bool => false)

private theorem movingSwap : ((build swap).s ≫ (build swap).p) false = true := by
  calc
    _ = swap false := congrArg (fun k : Bool ⟶ Bool => k false) (build swap).factorization
    _ = true := rfl

private theorem movingSection : (build swap).s ≫ (build swap).q = 𝟙 Bool :=
  (build swap).sectionRetraction

private theorem movingEndpointPullback :
    IsPullback (build swap).g (prod.lift (build swap).q (build swap).p)
      (prod.lift (𝟙 Bool) (𝟙 Bool)) (prod.map swap (𝟙 Bool)) :=
  (build swap).endpointPullback

private theorem positiveTrivialProjection : IsIso (build swap).p :=
  ((build swap).weakIffTrivialProjection.mp (by infer_instance)).2

private theorem negativeCollapse : ¬ IsIso collapse := by
  intro h
  have hi := (CategoryTheory.isIso_iff_bijective collapse).mp h
  have hi' : Function.Injective collapse := hi.1
  have he : false = true := @hi' false true (show collapse false = collapse true from rfl)
  cases he

private theorem negativeProjection : ¬ IsIso (build collapse).p := by
  intro hp
  exact negativeCollapse ((build collapse).weakIffTrivialProjection.mpr ⟨top_apply _, hp⟩)

private theorem negativeFibrationProjection : (⊤ : MorphismProperty (Type)) (build collapse).p :=
  (build collapse).fibrationProjection

private theorem trivialRetractionForCollapse : IsIso (build collapse).q :=
  (build collapse).trivialRetraction.2

end Moving
end LeanFormalizations.RVBrownPath

#print axioms LeanFormalizations.RVBrownPath.Moving.movingSwap
#print axioms LeanFormalizations.RVBrownPath.Moving.movingSection
#print axioms LeanFormalizations.RVBrownPath.Moving.movingEndpointPullback
#print axioms LeanFormalizations.RVBrownPath.Moving.positiveTrivialProjection
#print axioms LeanFormalizations.RVBrownPath.Moving.negativeCollapse
#print axioms LeanFormalizations.RVBrownPath.Moving.negativeProjection
#print axioms LeanFormalizations.RVBrownPath.Moving.negativeFibrationProjection
#print axioms LeanFormalizations.RVBrownPath.Moving.trivialRetractionForCollapse

end
