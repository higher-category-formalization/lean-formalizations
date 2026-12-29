module

import LeanFormalizations.Quasicategories.SectionSpaceFunctorOver
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! Composition of two nonidentity coefficient inclusions on actual
parameterized sections, in the original slice and its chosen pullback.
The test compares uncurried maps of the entire parameterized family. -/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev I : SSet.{0} := Δ[1]
private abbrev T : SSet.{0} := Δ[2]
private abbrev U : SSet.{0} := Δ[3]
private abbrev e : I ⟶ T := stdSimplex.δ (0 : Fin 3)
private abbrev j : T ⟶ U := stdSimplex.δ (0 : Fin 4)
private noncomputable abbrev p : T ⊗ I ⟶ T := fst T I
private noncomputable abbrev q : T ⊗ T ⟶ T := fst T T
private noncomputable abbrev r : T ⊗ U ⟶ T := fst T U
private noncomputable abbrev P := Over.mk p
private noncomputable abbrev Q := Over.mk q
private noncomputable abbrev R := Over.mk r
private noncomputable def f : T ⊗ I ⟶ T ⊗ T := lift (fst T I) (snd T I ≫ e)
private noncomputable def k : T ⊗ T ⟶ T ⊗ U := lift (fst T T) (snd T T ≫ j)
private noncomputable def m : P ⟶ Q := Over.homMk f (CartesianMonoidalCategory.lift_fst _ _)
private noncomputable def n : Q ⟶ R := Over.homMk k (CartesianMonoidalCategory.lift_fst _ _)
private noncomputable abbrev PB := Over.pullback e

private noncomputable def originalFamily : I ⊗ I ⟶ T ⊗ I :=
  lift (fst I I ≫ e) (snd I I)
private theorem originalOver : originalFamily ≫ p = fst I I ≫ e :=
  CartesianMonoidalCategory.lift_fst _ _
private noncomputable def originalSection : I ⟶ sectionSpace p e :=
  (sectionSpaceHomEquiv p e I).symm ⟨originalFamily, originalOver⟩
private theorem originalSection_val :
    (sectionSpaceHomEquiv p e I originalSection).val = originalFamily :=
  congrArg Subtype.val ((sectionSpaceHomEquiv p e I).apply_symm_apply _)

private noncomputable def changedFamily : I ⊗ I ⟶ pullback p e :=
  pullback.lift originalFamily (fst I I) originalOver
private theorem changedOver :
    changedFamily ≫ pullback.snd p e = fst I I ≫ 𝟙 I := by
  have h : changedFamily ≫ pullback.snd p e = fst I I :=
    pullback.lift_snd originalFamily (fst I I) originalOver
  rw [Category.comp_id]
  exact h
private noncomputable def changedSection : I ⟶ sectionSpace (pullback.snd p e) (𝟙 I) :=
  (sectionSpaceHomEquiv (pullback.snd p e) (𝟙 I) I).symm ⟨changedFamily, changedOver⟩
private theorem changedSection_val :
    (sectionSpaceHomEquiv (pullback.snd p e) (𝟙 I) I changedSection).val = changedFamily :=
  congrArg Subtype.val ((sectionSpaceHomEquiv (pullback.snd p e) (𝟙 I) I).apply_symm_apply _)

private theorem composedActualMap_fst :
    (PB.map (m ≫ n)).left ≫ pullback.fst r e = pullback.fst p e ≫ (m ≫ n).left := by
  have hmn : (m ≫ n).left ≫ r = p := Over.w (m ≫ n)
  have hLift : (pullback.fst p e ≫ (m ≫ n).left) ≫ r = pullback.snd p e ≫ e := by
    rw [Category.assoc, hmn, pullback.condition]
  exact pullback.lift_fst (pullback.fst p e ≫ (m ≫ n).left) (pullback.snd p e) hLift

private theorem applyBothCoefficients :
    originalFamily ≫ (m ≫ n).left ≫ snd T U = snd I I ≫ e ≫ j := by
  change originalFamily ≫ (f ≫ k) ≫ snd T U = _
  have hk : k ≫ snd T U = snd T T ≫ j := CartesianMonoidalCategory.lift_snd _ _
  have hf : f ≫ snd T T = snd T I ≫ e := CartesianMonoidalCategory.lift_snd _ _
  have hs : originalFamily ≫ snd T I = snd I I := CartesianMonoidalCategory.lift_snd _ _
  simp only [Category.assoc]
  rw [hk, ← Category.assoc f, hf, Category.assoc, ← Category.assoc originalFamily, hs]

/-- In both slices, evaluate the two maps applied in sequence by composing
their strict section-space maps, and inspect the actual coefficient map
on the whole parameter interval. The result is the face [2,3] of Δ³. -/
private theorem compositeCoefficientsInBothSlices :
    (sectionSpaceHomEquiv r e I
      ((originalSection ≫ (strictSectionSpaceFunctor e).map m) ≫
        (strictSectionSpaceFunctor e).map n)).val ≫ snd T U = snd I I ≫ e ≫ j ∧
    (sectionSpaceHomEquiv (pullback.snd r e) (𝟙 I) I
      ((changedSection ≫ (strictSectionSpaceFunctor (𝟙 I)).map (PB.map m)) ≫
        (strictSectionSpaceFunctor (𝟙 I)).map (PB.map n))).val ≫ pullback.fst r e ≫ snd T U =
      snd I I ≫ e ≫ j := by
  let F := strictSectionSpaceFunctor e
  let G := strictSectionSpaceFunctor (𝟙 I)
  let M := (PB.map (m ≫ n)).left
  have ho : (m ≫ n).left ≫ r = p := Over.w (m ≫ n)
  have hp : M ≫ pullback.snd r e = pullback.snd p e := Over.w (PB.map (m ≫ n))
  have hOld : (originalSection ≫ F.map m) ≫ F.map n =
      originalSection ≫ sectionSpacePostcompose p r (m ≫ n).left ho e :=
    (Category.assoc originalSection (F.map m) (F.map n)).trans
      (congrArg (originalSection ≫ ·)
        ((F.map_comp m n).symm.trans (strictSectionSpaceFunctor_map e (m ≫ n))))
  have hNew : (changedSection ≫ G.map (PB.map m)) ≫ G.map (PB.map n) =
      changedSection ≫ sectionSpacePostcompose (pullback.snd p e) (pullback.snd r e) M hp (𝟙 I) :=
    (Category.assoc changedSection (G.map (PB.map m)) (G.map (PB.map n))).trans
      (congrArg (changedSection ≫ ·)
        (((PB ⋙ G).map_comp m n).symm.trans
          (strictSectionSpaceFunctor_map (𝟙 I) (PB.map (m ≫ n)))))
  constructor
  · calc
      _ = (sectionSpaceHomEquiv r e I
          (originalSection ≫ sectionSpacePostcompose p r (m ≫ n).left ho e)).val ≫ snd T U :=
        congrArg (fun t : I ⟶ sectionSpace r e ↦
          (sectionSpaceHomEquiv r e I t).val ≫ snd T U) hOld
      _ = _ := by
        rw [sectionSpaceHomEquiv_comp_postcompose, originalSection_val, Category.assoc]
        exact applyBothCoefficients
  · have hu₁ : changedFamily ≫ pullback.fst p e = originalFamily := pullback.lift_fst _ _ _
    have hu₂ : changedFamily ≫ M ≫ pullback.fst r e = originalFamily ≫ (m ≫ n).left := by
      rw [show M ≫ pullback.fst r e = pullback.fst p e ≫ (m ≫ n).left from composedActualMap_fst,
        ← Category.assoc, hu₁]
    calc
      _ = (sectionSpaceHomEquiv (pullback.snd r e) (𝟙 I) I
          (changedSection ≫ sectionSpacePostcompose (pullback.snd p e) (pullback.snd r e)
            M hp (𝟙 I))).val ≫ pullback.fst r e ≫ snd T U :=
        congrArg (fun t : I ⟶ sectionSpace (pullback.snd r e) (𝟙 I) ↦
          (sectionSpaceHomEquiv (pullback.snd r e) (𝟙 I) I t).val ≫ pullback.fst r e ≫ snd T U)
          hNew
      _ = originalFamily ≫ (m ≫ n).left ≫ snd T U := by
        rw [sectionSpaceHomEquiv_comp_postcompose, changedSection_val]
        simpa only [Category.assoc] using congrArg (· ≫ snd T U) hu₂
      _ = _ := applyBothCoefficients

#print axioms compositeCoefficientsInBothSlices

end LeanFormalizations.Quasicategories
