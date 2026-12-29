module

import LeanFormalizations.Quasicategories.SectionSpacePostcompositionFibration
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.PostcomposeFibration.Regression

open SSet

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev K := (Δ[0] : SSet.{0})
private abbrev D := (SimplicialObject.const (Type 0)).obj Bool
private abbrev B := I ⊗ D
private abbrev E := B ⊗ D
private abbrev pB : B ⟶ I := fst I D
private abbrev q : E ⟶ B := fst B D
private abbrev pE : E ⟶ I := q ≫ pB

private abbrev r : sectionSpace pE (𝟙 I) ⟶ sectionSpace pB (𝟙 I) :=
  sectionSpacePostcompose pE pB q rfl (𝟙 I)

private abbrev v := functionSpaceDiagramPoint (𝟙 I)
private abbrev e₁ := pullback.fst ((ihom I).map pE) v
private abbrev b₁ := pullback.fst ((ihom I).map pB) v
private abbrev e₀ := pullback.snd ((ihom I).map pE) v
private abbrev b₀ := pullback.snd ((ihom I).map pB) v

-- The base diagram is the nonconstant identity of the walking edge.
example : IsPullback r e₁ b₁ ((ihom I).map q) :=
  isPullback_sectionSpacePostcompose pE pB q rfl (𝟙 I)

example : r ≫ b₁ = e₁ ≫ (ihom I).map q :=
  sectionSpacePostcompose_fst pE pB q rfl (𝟙 I)

example : r ≫ b₀ = e₀ :=
  sectionSpacePostcompose_snd pE pB q rfl (𝟙 I)

private def β : I ⊗ K ⟶ B := lift (fst I K) (SSet.const false)

private def sB : K ⟶ sectionSpace pB (𝟙 I) :=
  (sectionSpaceHomEquiv pB (𝟙 I) K).symm
    ⟨β, by simp only [β, pB, CartesianMonoidalCategory.lift_fst, Category.comp_id]⟩

private theorem sB_family :
    (sectionSpaceHomEquiv pB (𝟙 I) K sB).val = β := by
  unfold sB
  rw [Equiv.apply_symm_apply]

private def family (b : Bool) : I ⊗ K ⟶ E := lift β (SSet.const b)

private theorem family_over (b : Bool) :
    family b ≫ pE = fst I K ≫ 𝟙 I := by
  simp only [family, pE, q, pB, β, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst, Category.comp_id]

private def liftSection (b : Bool) : K ⟶ sectionSpace pE (𝟙 I) :=
  (sectionSpaceHomEquiv pE (𝟙 I) K).symm ⟨family b, family_over b⟩

private theorem liftSection_family (b : Bool) :
    (sectionSpaceHomEquiv pE (𝟙 I) K (liftSection b)).val = family b := by
  unfold liftSection
  rw [Equiv.apply_symm_apply]

example (b : Bool) : liftSection b ≫ r = sB := by
  apply (sectionSpaceHomEquiv pB (𝟙 I) K).injective
  apply Subtype.ext
  change (sectionSpaceHomEquiv pB (𝟙 I) K
    (liftSection b ≫ sectionSpacePostcompose pE pB q rfl (𝟙 I))).val = _
  rw [sectionSpaceHomEquiv_comp_postcompose, liftSection_family, sB_family]
  exact CartesianMonoidalCategory.lift_fst _ _

-- The two actual sections have unequal private-sheet coordinates although
-- postcomposition takes both to the same prescribed first-sheet family.
example : liftSection false ≠ liftSection true := by
  intro h
  have he : family false = family true := by
    rw [← liftSection_family false, ← liftSection_family true, h]
  have hd : (SSet.const false : I ⊗ K ⟶ D) = SSet.const true := by
    simpa only [family, CartesianMonoidalCategory.lift_snd] using
      congrArg (fun f : I ⊗ K ⟶ E => f ≫ snd B D) he
  let k : K ⟶ I ⊗ K := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
  let z : (I ⊗ K) _⦋0⦌ := SSet.yonedaEquiv k
  have hbool : false = true :=
    ConcreteCategory.congr_hom (congr_app hd (Opposite.op ⦋0⦌)) z
  exact Bool.false_ne_true hbool

example (hq : rightFibrations q) : rightFibrations r :=
  rightFibrations_sectionSpacePostcompose pE pB q rfl (𝟙 I) hq

example (hq : rightFibrations q) (hpB : rightFibrations pB) : Fibration r :=
  fibration_sectionSpacePostcompose pE pB q rfl (𝟙 I) hq hpB

-- The cylinder projection of the walking isomorphism, over the nonconstant
-- identity diagram of the ordinary edge, gives an actual all-mono lift test.
private theorem cylinderPostcomposeRlp :
    let q' := fst I SSet.coherentIso
    (monomorphisms SSet.{0}).rlp
      (sectionSpacePostcompose (q' ≫ 𝟙 I) (𝟙 I) q' rfl (𝟙 I)) :=
  rlp_monomorphisms_sectionSpacePostcompose _ _ _ rfl _ (SSet.coherentIso.rlp_cylinder_fst I)

#print axioms LeanFormalizations.Quasicategories.PostcomposeFibration.isPullback_sectionSpacePostcompose
#print axioms LeanFormalizations.Quasicategories.PostcomposeFibration.sectionSpacePostcompose_fst
#print axioms LeanFormalizations.Quasicategories.PostcomposeFibration.sectionSpacePostcompose_snd
#print axioms LeanFormalizations.Quasicategories.PostcomposeFibration.rightFibrations_sectionSpacePostcompose
#print axioms LeanFormalizations.Quasicategories.PostcomposeFibration.fibration_sectionSpacePostcompose

#print axioms rlp_monomorphisms_sectionSpacePostcompose
#print axioms cylinderPostcomposeRlp

end

end LeanFormalizations.Quasicategories.PostcomposeFibration.Regression
