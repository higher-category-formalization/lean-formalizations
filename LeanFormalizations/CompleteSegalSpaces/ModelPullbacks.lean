module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalPullbacks
public import LeanFormalizations.CompleteSegalSpaces.RowZeroIsofibrations
public import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.Order.Fin.Basic

/-!
# Pullback preservation on the fibrant models

The complete Segal space and quasicategory inclusions create pullbacks
along the chosen isofibrations. The ambient coherent nerve and zero row
preserve limits as right adjoints. Hence their restrictions preserve
these pullbacks in Riehl–Verity, *Elements of ∞-Category Theory*,
1.2.10, E.1.1, E.1.3 and E.2.2.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The restricted zero row preserves pullbacks along Reedy fibrations of
complete Segal spaces. -/
theorem rowZeroOnCompleteSegalSpaces_preservesPullbackOfReedyFibration
    {X Y Z : CompleteSegalSpace.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (hf : IsReedyFibration f.hom) :
    PreservesLimit (cospan f g) rowZeroOnCompleteSegalSpaces.{u} := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let J := ObjectProperty.ι SSet.Quasicategory.{u}
  let : HasLimit (cospan f g ⋙ I) := hasLimit_of_iso (cospanCompIso I f g).symm
  let := createsPullbackOfReedyFibration f g hf
  let : PreservesLimitsOfShape WalkingCospan rowZero.{u} :=
    verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits.preservesLimitsOfShape
  let : PreservesLimit (cospan f g) (rowZeroOnCompleteSegalSpaces.{u} ⋙ J) := by
    change PreservesLimit (cospan f g) (I ⋙ rowZero.{u})
    infer_instance
  exact preservesLimit_of_reflects_of_preserves rowZeroOnCompleteSegalSpaces J

/-- The restricted coherent nerve preserves pullbacks along coherent
isofibrations of quasicategories. -/
theorem coherentNerveOnQCat_preservesPullbackOfIsofibration
    {X Y Z : SSet.QCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : SSet.quasicategoryIsofibrations f.hom) :
    PreservesLimit (cospan f g) coherentNerveOnQCat.{u} := by
  let I := ObjectProperty.ι SSet.Quasicategory.{u}
  let J := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let : HasLimit (cospan f g ⋙ I) := hasLimit_of_iso (cospanCompIso I f g).symm
  let := SSet.QCat.createsPullbackOfIsofibration f g hf
  let : PreservesLimitsOfShape WalkingCospan coherentNerve.{u} :=
    coherentNerveAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape
  let : PreservesLimit (cospan f g) (coherentNerveOnQCat.{u} ⋙ J) := by
    change PreservesLimit (cospan f g) (I ⋙ coherentNerve.{u})
    infer_instance
  exact preservesLimit_of_reflects_of_preserves coherentNerveOnQCat J

set_option backward.isDefEq.respectTransparency false in
/-- The two comparisons, followed by zero-row recovery on each leg,
agree with zero-row recovery on the pullback. -/
theorem coherentNerveOnQCatCompRowZeroIso_pullbackComparison
    {X Y Z : SSet.QCat.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g]
    [HasPullback (coherentNerveOnQCat.map f) (coherentNerveOnQCat.map g)]
    [HasPullback (rowZeroOnCompleteSegalSpaces.map (coherentNerveOnQCat.map f))
      (rowZeroOnCompleteSegalSpaces.map (coherentNerveOnQCat.map g))] :
    let N := coherentNerveOnQCat.{u}
    let R := rowZeroOnCompleteSegalSpaces.{u}
    let e := coherentNerveOnQCatCompRowZeroIso.{u}
    R.map (pullbackComparison N f g) ≫ pullbackComparison R (N.map f) (N.map g) ≫
      pullback.map (R.map (N.map f)) (R.map (N.map g)) f g
        (e.hom.app X) (e.hom.app Y) (e.hom.app Z)
        (e.hom.naturality f) (e.hom.naturality g) =
      e.hom.app (pullback f g) := by
  intro N R e
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullbackComparison_comp_fst_assoc,
      ← R.map_comp_assoc, pullbackComparison_comp_fst]
    exact e.hom.naturality (pullback.fst f g)
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullbackComparison_comp_snd_assoc,
      ← R.map_comp_assoc, pullbackComparison_comp_snd]
    exact e.hom.naturality (pullback.snd f g)

-- The product projection with a walking isomorphism factor is pulled back
-- along the first edge of a directed triangle. Check both comparisons
-- and their projections on the actual selected pullbacks.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := CategoryTheory.nerve (Fin 3)
    let C := CategoryTheory.nerve (Fin 2)
    let A := SSet.coherentIso.{0} ⨯ B
    let r : A ⟶ B := prod.snd
    let hr : SSet.quasicategoryIsofibrations r :=
      SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
        (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso)
    letI : SSet.InnerFibration r := ((SSet.quasicategoryIsofibrations_iff r).1 hr).1
    let X : SSet.QCat.{0} := ⟨A, SSet.quasicategory_of_innerFibration r⟩
    let Y : SSet.QCat.{0} := ⟨C, inferInstance⟩
    let Z : SSet.QCat.{0} := ⟨B, inferInstance⟩
    let f : X ⟶ Z := ObjectProperty.homMk r
    let g : Y ⟶ Z := ObjectProperty.homMk
      (CategoryTheory.nerveMap (Fin.castSuccOrderEmb (n := 2)).monotone.functor)
    let N := coherentNerveOnQCat.{0}
    let R := rowZeroOnCompleteSegalSpaces.{0}
    ∃ h₀ : HasPullback f g, ∃ h₁ : HasPullback (N.map f) (N.map g),
      ∃ h₂ : HasPullback (R.map (N.map f)) (R.map (N.map g)),
        letI := h₀
        letI := h₁
        letI := h₂
        let e := coherentNerveOnQCatCompRowZeroIso.{0}
        IsIso (pullbackComparison N f g) ∧
          pullbackComparison N f g ≫ pullback.fst _ _ = N.map (pullback.fst f g) ∧
          pullbackComparison N f g ≫ pullback.snd _ _ = N.map (pullback.snd f g) ∧
          IsIso (pullbackComparison R (N.map f) (N.map g)) ∧
          pullbackComparison R (N.map f) (N.map g) ≫ pullback.fst _ _ =
            R.map (pullback.fst (N.map f) (N.map g)) ∧
          pullbackComparison R (N.map f) (N.map g) ≫ pullback.snd _ _ =
            R.map (pullback.snd (N.map f) (N.map g)) ∧
          R.map (pullbackComparison N f g) ≫ pullbackComparison R (N.map f) (N.map g) ≫
            pullback.map (R.map (N.map f)) (R.map (N.map g)) f g
              (e.hom.app X) (e.hom.app Y) (e.hom.app Z)
              (e.hom.naturality f) (e.hom.naturality g) =
            e.hom.app (pullback f g) := by
  intro B C A r hr X Y Z f g N R
  let I := ObjectProperty.ι SSet.Quasicategory.{0}
  let : HasLimit (cospan f g ⋙ I) := hasLimit_of_iso (cospanCompIso I f g).symm
  let := SSet.QCat.createsPullbackOfIsofibration f g hr
  let h₀ : HasPullback f g := hasLimit_of_created (cospan f g) I
  let : HasPullback f g := h₀
  let : PreservesLimit (cospan f g) N := coherentNerveOnQCat_preservesPullbackOfIsofibration f g hr
  let h₁ : HasPullback (N.map f) (N.map g) := hasPullback_of_preservesPullback N f g
  let : HasPullback (N.map f) (N.map g) := h₁
  have hN : IsReedyFibration (N.map f).hom := by
    change IsReedyFibration (coherentNerve.map r)
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hr
  let : PreservesLimit (cospan (N.map f) (N.map g)) R :=
    rowZeroOnCompleteSegalSpaces_preservesPullbackOfReedyFibration (N.map f) (N.map g) hN
  let h₂ : HasPullback (R.map (N.map f)) (R.map (N.map g)) :=
    hasPullback_of_preservesPullback R (N.map f) (N.map g)
  let : HasPullback (R.map (N.map f)) (R.map (N.map g)) := h₂
  exact ⟨h₀, h₁, h₂, inferInstance, pullbackComparison_comp_fst N f g, pullbackComparison_comp_snd N f g,
    inferInstance, pullbackComparison_comp_fst R (N.map f) (N.map g),
    pullbackComparison_comp_snd R (N.map f) (N.map g),
    coherentNerveOnQCatCompRowZeroIso_pullbackComparison f g⟩

end LeanFormalizations.CompleteSegalSpaces
