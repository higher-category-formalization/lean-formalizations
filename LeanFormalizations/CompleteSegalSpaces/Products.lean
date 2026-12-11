module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Products of complete Segal spaces

Horizontal weighted limits preserve limits in their simplicial-space
target. For a product, the lifts for each factor assemble into a lift
through the product cone. Applied to the actual matching, inner-horn, and
coherent-isomorphism restrictions, this shows that products of complete
Segal spaces are complete Segal spaces, including the terminal object.
This is the product part of Riehl–Verity, *Elements of ∞-Category Theory*,
E.1.3 and E.2.2.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.CompleteSegalSpaces

/-- A fixed horizontal weight gives a functor on simplicial spaces. -/
def horizontalWeightedLimitFunctor (K : SSet.{u}) : SimplicialObject SSet.{u} ⥤ SSet.{u} where
  obj X := horizontalWeightedLimit X K
  map f := horizontalWeightedLimitMap f K
  map_id X := by
    ext d a
    change K ⟶ horizontalColumn X d at a
    change a ≫ whiskerRight (𝟙 X) ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d) = a
    rw [whiskerRight_id', Category.comp_id]
  map_comp f g := by
    ext d a
    change K ⟶ horizontalColumn _ d at a
    let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    change a ≫ whiskerRight (f ≫ g) E = (a ≫ whiskerRight f E) ≫ whiskerRight g E
    rw [whiskerRight_comp, Category.assoc]

/-- Horizontal weighted limits preserve limits in the simplicial-space target. -/
instance horizontalWeightedLimitFunctor_preservesLimitsOfShape (K : SSet.{u})
    (J : Type v) [Category.{w} J] [HasLimitsOfShape J (Type u)] :
    PreservesLimitsOfShape J (horizontalWeightedLimitFunctor K) := by
  apply preservesLimitsOfShape_of_evaluation
  intro d
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
  change PreservesLimitsOfShape J
    (((whiskeringRight SimplexCategoryᵒᵖ SSet.{u} (Type u)).obj E) ⋙ coyoneda.obj (op K))
  infer_instance

/-- Horizontal restriction is natural in the simplicial-space target. -/
def horizontalRestrictionNatTrans {K L : SSet.{u}} (i : K ⟶ L) :
    horizontalWeightedLimitFunctor L ⟶ horizontalWeightedLimitFunctor K where
  app X := horizontalRestriction X i
  naturality {_ _} f := by
    ext d a
    exact (Category.assoc _ _ _).symm

/-- The actual matching maps form a natural transformation. -/
def matchingMapNatTrans (n : ℕ) :
    (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋n⦌) ⟶ horizontalWeightedLimitFunctor ∂Δ[n] where
  app X := matchingMap X n
  naturality {_ _} f := (matchingMap_natural f n).symm

private theorem hasLiftingProperty_app_of_isLimit {C : Type*} [Category* C]
    {F G : C ⥤ SSet.{u}} (p : F ⟶ G) {J : Type v} {D : Discrete J ⥤ C}
    {c : Cone D} (hc : IsLimit c) [PreservesLimit D F] [PreservesLimit D G]
    {A B : SSet.{u}} (i : A ⟶ B)
    (h : ∀ j, HasLiftingProperty i (p.app (D.obj j))) :
    HasLiftingProperty i (p.app c.pt) := by
  constructor
  intro a b sq
  let hF := isLimitOfPreserves F hc
  let hG := isLimitOfPreserves G hc
  have sj (j : Discrete J) :
      CommSq (a ≫ F.map (c.π.app j)) i (p.app (D.obj j)) (b ≫ G.map (c.π.app j)) := by
    constructor
    rw [Category.assoc, p.naturality, ← Category.assoc, sq.w, Category.assoc]
  have fills (j : Discrete J) :
      ∃ l, i ≫ l = a ≫ F.map (c.π.app j) ∧ l ≫ p.app (D.obj j) = b ≫ G.map (c.π.app j) := by
    let := (h j).sq_hasLift (sj j)
    exact ⟨(sj j).lift, (sj j).fac_left, (sj j).fac_right⟩
  choose l hl hr using fills
  let t : Cone (D ⋙ F) := Cone.mk B (Discrete.natTrans l)
  refine CommSq.HasLift.mk' { l := hF.lift t, fac_left := ?_, fac_right := ?_ }
  · apply hF.hom_ext
    intro j
    rw [Category.assoc, hF.fac]
    exact hl j
  · apply hG.hom_ext
    intro j
    change (hF.lift t ≫ p.app c.pt) ≫ G.map (c.π.app j) = b ≫ G.map (c.π.app j)
    rw [Category.assoc, ← p.naturality, ← Category.assoc]
    change (hF.lift t ≫ (F.mapCone c).π.app j) ≫ p.app (D.obj j) = _
    rw [hF.fac]
    exact hr j

/-- A product of complete Segal spaces, computed in simplicial spaces,
satisfies all three defining lifting conditions. -/
instance isCompleteSegalSpaceSpec_closedUnderProducts (J : Type v)
    [HasLimitsOfShape (Discrete J) (Type u)] :
    ObjectProperty.IsClosedUnderLimitsOfShape IsCompleteSegalSpaceSpec.{u} (Discrete J) where
  limitsOfShape_le := by
    rintro X ⟨P⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n
      apply (SSet.modelCategoryQuillen.fibration_iff _).2
      intro A B i hi
      exact hasLiftingProperty_app_of_isLimit (matchingMapNatTrans n) P.isLimit i
        (fun j => (SSet.modelCategoryQuillen.fibration_iff _).1 ((P.prop_diag_obj j).1.1 n) _ hi)
    · intro n i h₀ h₁ A B j hj
      exact hasLiftingProperty_app_of_isLimit (horizontalRestrictionNatTrans Λ[n + 2, i].ι)
        P.isLimit j (fun k => (P.prop_diag_obj k).1.2 n i h₀ h₁ _ hj)
    · intro A B i hi
      exact hasLiftingProperty_app_of_isLimit (horizontalRestrictionNatTrans SSet.coherentIso.sourceInclusion)
        P.isLimit i (fun j => (P.prop_diag_obj j).2 _ hi)

example : HasTerminal CompleteSegalSpace.{u} :=
  inferInstance

noncomputable example (J : Type u) :
    CreatesLimitsOfShape (Discrete J) (ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}) :=
  inferInstance

-- In the square of the two-element discrete space, changing the first
-- coordinate gives a different map, as detected by the first projection.
example :
    let X : CompleteSegalSpace.{0} := ⟨constantDiscrete Bool, isCompleteSegalSpaceSpec_constantDiscrete _⟩
    let flip : X ⟶ X := ObjectProperty.homMk
      ((SimplicialObject.const SSet.{0}).map
        ((SimplicialObject.const (Type 0)).map (↾Bool.not : Bool ⟶ Bool)))
    (Limits.prod.lift (𝟙 X) (𝟙 X) : X ⟶ X ⨯ X) ≠ Limits.prod.lift flip (𝟙 X) := by
  intro X flip h
  have hfst : 𝟙 X = flip := by
    have hp := congrArg (fun k => k ≫ Limits.prod.fst) h
    simpa only [Limits.prod.lift_fst] using hp
  have hzero := congrArg (fun k : X ⟶ X => ((k.hom.app (op ⦋0⦌)).app (op ⦋0⦌)) false) hfst
  exact Bool.false_ne_true hzero

end LeanFormalizations.CompleteSegalSpaces
