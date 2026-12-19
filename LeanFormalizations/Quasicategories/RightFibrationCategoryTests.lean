module

import LeanFormalizations.Quasicategories.RightFibrationCategory
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.RightFibrationCategoryTests

open scoped SectionEnrichedSlice

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev K := (SimplicialObject.const (Type 0)).obj Bool
private abbrev T := (SimplicialObject.const (Type 0)).obj Unit
private abbrev q : K ⟶ T := SSet.const ()
private abbrev c : I ⟶ T := SSet.const ()
private abbrev E := pullback q c
private abbrev p : E ⟶ I := pullback.snd q c
private abbrev sheet : E ⟶ K := pullback.fst q c
private abbrev flip : K ⟶ K := (SimplicialObject.const (Type 0)).map (TypeCat.ofHom Bool.not)

private theorem toT {A : SSet.{0}} (f g : A ⟶ T) : f = g := by
  ext n x
  exact @Subsingleton.elim Unit inferInstance _ _

private theorem hp : rightFibrations p := by
  have h : rightFibrations q := by
    have h := (HomotopicalAlgebra.fibration_iff q).mp (SSet.fibration_of_const q)
    rw [kanFibrations_eq_left_inf_right] at h
    exact h.2
  exact rightFibrations.pullback_snd q c h

private abbrev b : RightFibrationCategory I := ⟨Over.mk p, hp⟩
private abbrev a : RightFibrationCategory I := ⟨Over.mk (𝟙 I), rightFibrations.id_mem _⟩
private abbrev forgetSheet : b ⟶ a := ⟨Over.homMk p (Category.comp_id _)⟩
private abbrev swap : b ⟶ b := ⟨Over.homMk
  (pullback.lift (sheet ≫ flip) p (toT _ _)) (pullback.lift_snd _ _ _)⟩

-- The parameter is the sheet, not a constant choice. The base coordinate varies over Δ¹.
private abbrev familyMap : I ⊗ K ⟶ E := pullback.lift (snd I K) (fst I K) (toT _ _)
private def family : K ⟶ sectionSpace p (𝟙 I) :=
  (sectionSpaceHomEquiv p (𝟙 I) K).symm ⟨familyMap, by simp [familyMap, p]⟩

-- Restrict the shape along the covering and then change coefficients by the sheet involution.
-- The output still sees the parameter, and its sheet has changed.
private theorem composite_sheet :
    (sectionSpaceHomEquiv p p K (family ≫ eHomWhiskerRight SSet forgetSheet b ≫
      eHomWhiskerLeft SSet b swap)).val ≫ sheet = snd E K ≫ flip := by
  rw [RightFibrationCategory.whiskerRight, RightFibrationCategory.whiskerLeft]
  let r : sectionSpace p (𝟙 I) ⟶ sectionSpace p p := (sectionSpaceFunctor p).map forgetSheet.hom.op
  let s : sectionSpace p p ⟶ sectionSpace p p := sectionSpacePostcompose p p swap.hom.left swap.hom.w p
  change (sectionSpaceHomEquiv p p K (family ≫ r ≫ s)).val ≫ sheet = _
  rw [← Category.assoc family r s]
  have restr : (sectionSpaceHomEquiv p p K (family ≫ r)).val = p ▷ K ≫ familyMap := by
    calc
      _ = p ▷ K ≫ (sectionSpaceHomEquiv p (𝟙 I) K family).val :=
        sectionSpaceHomEquiv_comp_map p forgetSheet.hom family
      _ = _ := by simp [family]
  have post := sectionSpaceHomEquiv_comp_postcompose p p swap.hom.left swap.hom.w p (family ≫ r)
  calc
    _ = ((sectionSpaceHomEquiv p p K (family ≫ r)).val ≫ swap.hom.left) ≫ sheet :=
      congrArg (· ≫ sheet) post
    _ = ((p ▷ K ≫ familyMap) ≫ swap.hom.left) ≫ sheet := congrArg (fun f ↦ (f ≫ _) ≫ sheet) restr
    _ = _ := by simp [sheet, familyMap, Category.assoc]

private abbrev basePoint : E _⦋0⦌ :=
  familyMap.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0, false)

-- These are distinct strict maps of right fibrations over the very same walking edge.
example : swap ≠ 𝟙 b := by
  intro h
  have hs := congrArg (fun f : b ⟶ b ↦ f.hom.left ≫ sheet) h
  change (pullback.lift _ _ _ ≫ pullback.fst _ _) = 𝟙 E ≫ sheet at hs
  rw [pullback.lift_fst, Category.id_comp] at hs
  have h' := congrArg (fun f : E ⟶ K ↦ f.app (Opposite.op ⦋0⦌) basePoint) hs
  -- The sheet of this vertex is false by the pullback's first projection.
  have h₀ : sheet.app (Opposite.op ⦋0⦌) basePoint = false := by
    have hmap : familyMap ≫ sheet = snd I K := pullback.lift_fst _ _ _
    exact congrArg (fun f : I ⊗ K ⟶ K ↦ f.app (Opposite.op ⦋0⦌)
      (SSet.stdSimplex.obj₀Equiv.symm 0, false)) hmap
  change Bool.not (sheet.app _ basePoint) = sheet.app _ basePoint at h'
  rw [h₀] at h'
  exact Bool.noConfusion h'

-- On a fixed source vertex, both values of the parameter survive the two whiskerings.
example : let out := (sectionSpaceHomEquiv p p K (family ≫ eHomWhiskerRight SSet forgetSheet b ≫
      eHomWhiskerLeft SSet b swap)).val ≫ sheet
    out.app (Opposite.op ⦋0⦌) (basePoint, false) = true ∧
      out.app (Opposite.op ⦋0⦌) (basePoint, true) = false := by
  dsimp only
  rw [composite_sheet]
  exact ⟨rfl, rfl⟩

example : SSet.KanComplex (a ⟶[SSet] b) := inferInstance
example (S : SSet.{1}) : SSet.Quasicategory (SimplicialNerve (RightFibrationCategory S)) :=
  inferInstance

#print axioms sectionSpaceFibers
#print axioms SectionEnrichedSlice.whiskerLeft
#print axioms SectionEnrichedSlice.whiskerRight
#print axioms SectionEnrichedSlice.enrichment
#print axioms RightFibrationCategory.inclusion
#print axioms RightFibrationCategory.whiskerLeft
#print axioms RightFibrationCategory.whiskerRight
#print axioms RightFibrationCategory.homKan
#print axioms RightFibrationCategory.nerveQuasicategory

end

end LeanFormalizations.Quasicategories.RightFibrationCategoryTests
