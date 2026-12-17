module

public import LeanFormalizations.Quasicategories.LeftFibrationSmooth
public import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.SimplicialSlicePullbackLifting

/-!
# Ordinary anodyne base change along Kan fibrations

For an actual pullback in simplicial slices along a Kan fibration, every
ordinary anodyne map pulls back to another ordinary anodyne map. The two
one-sided comparisons cover all horn indices. Transpose the horn lifting
problems along the slice dependent product to extend this to arbitrary
anodyne maps.

This supplies the horn and anodyne tests of
[Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 4.6.2, p. 177](https://people.math.rochester.edu/faculty/doug/otherpapers/cisinski-HCHA.pdf#page=193)
for the Kan case. It does not identify geometric weak equivalences or
supply the full homotopy-Cartesian test there.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories
open SSet
open SSet.modelCategoryQuillen (J)

/-- Pullback along a Kan fibration takes every actual horn in the slice
to an ordinary anodyne map, including both extreme horn indices. -/
theorem anodyneExtensions_horn_slicePullback_of_kanFibration {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] (n : ℕ) (k : Fin (n + 2))
    (b : (Δ[n + 1] : SSet.{u}) ⟶ Y) :
    anodyneExtensions ((Over.pullback p).map
      (Over.homMk (SSet.horn (n + 1) k).ι :
        Over.mk ((SSet.horn (n + 1) k).ι ≫ b) ⟶ Over.mk b)).left := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 (inferInstance : Fibration p)
  rw [kanFibrations_eq_left_inf_right] at hp
  let j : Over.mk ((SSet.horn (n + 1) k).ι ≫ b) ⟶ Over.mk b := Over.homMk _
  by_cases hk : k < Fin.last (n + 1)
  · have hj : leftAnodyneExtensions j.left :=
      fun _ _ q hq ↦ hq _ (leftHornInclusions.intro k hk)
    exact leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyne_pullback_of_rightFibrations hp.2 j hj)
  · have hk' : 0 < k := by
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_last] at hk ⊢
      omega
    have hj : rightAnodyneExtensions j.left :=
      fun _ _ q hq ↦ hq _ (rightHornInclusions.intro k hk')
    exact rightAnodyneExtensions_le_anodyneExtensions _
      (smoothMaps_of_leftFibrations hp.1 j hj)

/-- Pullback along a Kan fibration preserves ordinary anodyne maps in the slice. -/
theorem anodyneExtensions_slicePullback_of_kanFibration {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] {A B : Over Y} (i : A ⟶ B)
    (hi : anodyneExtensions i.left) :
    anodyneExtensions ((Over.pullback p).map i).left := by
  rw [anodyneExtensions_eq_llp_rlp] at hi ⊢
  refine (slicePullback_llp_iff_generators p J J.rlp).2 ?_ i hi
  intro U V j hj b
  simp only [J, iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  rw [← anodyneExtensions_eq_llp_rlp]
  exact anodyneExtensions_horn_slicePullback_of_kanFibration p n k b

/-- The actual pullback of an anodyne map is inverted by Kan replacement. -/
theorem isIso_toKanHomotopyCategory_map_slicePullback_of_anodyne_of_kanFibration
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] {A B : Over Y} (i : A ⟶ B)
    (hi : anodyneExtensions i.left) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback p).map i).left) :=
  isIso_toKanHomotopyCategory_map_of_anodyneExtensions
    (anodyneExtensions_slicePullback_of_kanFibration p i hi)

end LeanFormalizations.Quasicategories
