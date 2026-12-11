module

public import LeanFormalizations.Quasicategories.PointFatJoinComparison

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Deformation of the standard fat point join

The cylinder deformation descends through the lower endpoint collapse. The
canonical comparison has an explicit section, and the descended deformation
is constant on each vertex. This is a standard-simplex calculation toward
HTT, Definition 4.2.1.1 and Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem pointFatJoin_isPushout (T : SSet.{u}) :
    IsPushout (leftCylinderEndpoint 0 T) (SSet.stdSimplex.isTerminalObj₀.from T)
      (pointFatJoinCylinder T) (pointFatJoinPoint T) :=
  IsPushout.of_hasPushout _ _

private theorem pointFatJoinCylinder_epi_stdSimplex (n : ℕ) :
    Epi (pointFatJoinCylinder (Δ[n] : SSet.{u})) := by
  let q := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let : IsSplitEpi q := IsSplitEpi.mk' ⟨s, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact (pointFatJoin_isPushout (Δ[n] : SSet.{u})).epi_inl_of_epi

private theorem pointFatJoinCylinder_condition (T : SSet.{u}) :
    leftCylinderEndpoint 0 T ≫ pointFatJoinCylinder T =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ pointFatJoinPoint T :=
  (pointFatJoin_isPushout T).w

private def lowerTrackMap (n : ℕ) : ((Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ Δ[n] :=
  (leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫
    prefixCylinderDeformation n ≫ CartesianMonoidalCategory.snd _ _

private theorem lower_prefixCylinderDeformation (n : ℕ) :
    (leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫
        prefixCylinderDeformation n = lowerTrackMap n ≫ leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prefixCylinderDeformation_fst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
    simp [leftCylinderEndpoint]
  · simp [lowerTrackMap, leftCylinderEndpoint, Category.assoc]

private theorem pointFatJoinCylinderTensor_isPushout (T : SSet.{u}) :
    IsPushout (leftCylinderEndpoint 0 T ▷ (Δ[1] : SSet.{u}))
      (SSet.stdSimplex.isTerminalObj₀.from T ▷ (Δ[1] : SSet.{u}))
      (pointFatJoinCylinder T ▷ (Δ[1] : SSet.{u})) (pointFatJoinPoint T ▷ (Δ[1] : SSet.{u})) := by
  exact (tensorRight (Δ[1] : SSet.{u})).map_isPushout (pointFatJoin_isPushout T)

private theorem pointFatJoinDeformation_arms (n : ℕ) :
    (leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫
        prefixCylinderDeformation n ≫ pointFatJoinCylinder (Δ[n] : SSet.{u}) =
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫
        CartesianMonoidalCategory.fst _ _ ≫ pointFatJoinPoint (Δ[n] : SSet.{u}) := by
  rw [← Category.assoc, lower_prefixCylinderDeformation, Category.assoc,
    pointFatJoinCylinder_condition, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ pointFatJoinPoint (Δ[n] : SSet.{u}))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The actual section of the fat point join comparison over a standard simplex. -/
def pointFatJoinStdSection (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ⟶ pointFatJoin Δ[n] :=
  prefixPointJoinCylinderSection n ≫ pointFatJoinCylinder (Δ[n] : SSet.{u})

/-- The section followed by the actual comparison is the identity. -/
theorem pointFatJoinStdSection_comp (n : ℕ) :
    pointFatJoinStdSection.{u} n ≫ pointFatJoinComparison (Δ[n] : SSet.{u}) = 𝟙 _ := by
  rw [pointFatJoinStdSection, Category.assoc, pointFatJoinComparison_onCylinder,
    cylinderToPrefixJoin_stdSimplex, prefixPointJoinCylinderSection_comp]

/-- The cylinder deformation descended through the fat point join pushout. -/
def pointFatJoinStdDeformation (n : ℕ) :
    (pointFatJoin (Δ[n] : SSet.{u}) ⊗ Δ[1]) ⟶ pointFatJoin Δ[n] :=
  (pointFatJoinCylinderTensor_isPushout (Δ[n] : SSet.{u})).desc
    (prefixCylinderDeformation n ≫ pointFatJoinCylinder (Δ[n] : SSet.{u}))
    (CartesianMonoidalCategory.fst _ _ ≫ pointFatJoinPoint (Δ[n] : SSet.{u}))
    (pointFatJoinDeformation_arms n)

/-- On the actual cylinder arm, the descended deformation is the cylinder deformation. -/
@[reassoc]
theorem pointFatJoinStdDeformation_onCylinder (n : ℕ) :
    (pointFatJoinCylinder (Δ[n] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫ pointFatJoinStdDeformation n =
      prefixCylinderDeformation n ≫ pointFatJoinCylinder (Δ[n] : SSet.{u}) :=
  (pointFatJoinCylinderTensor_isPushout (Δ[n] : SSet.{u})).inl_desc _ _ _

/-- On the collapsed point arm the deformation is constant in time. -/
@[reassoc]
theorem pointFatJoinStdDeformation_onPoint (n : ℕ) :
    (pointFatJoinPoint (Δ[n] : SSet.{u}) ▷ (Δ[1] : SSet.{u})) ≫ pointFatJoinStdDeformation n =
      CartesianMonoidalCategory.fst _ _ ≫ pointFatJoinPoint (Δ[n] : SSet.{u}) :=
  (pointFatJoinCylinderTensor_isPushout (Δ[n] : SSet.{u})).inr_desc _ _ _

/-- At time zero the actual comparison is followed by its section. -/
theorem ι₀_pointFatJoinStdDeformation (n : ℕ) :
    SSet.ι₀ ≫ pointFatJoinStdDeformation.{u} n =
      pointFatJoinComparison (Δ[n] : SSet.{u}) ≫ pointFatJoinStdSection n := by
  let := pointFatJoinCylinder_epi_stdSimplex.{u} n
  apply (cancel_epi (pointFatJoinCylinder (Δ[n] : SSet.{u}))).1
  rw [← SSet.ι₀_comp_assoc, pointFatJoinStdDeformation_onCylinder, ← Category.assoc,
    ι₀_prefixCylinderDeformation, pointFatJoinComparison_onCylinder_assoc,
    cylinderToPrefixJoin_stdSimplex, pointFatJoinStdSection, Category.assoc]

/-- At time one the descended deformation is the identity. -/
theorem ι₁_pointFatJoinStdDeformation (n : ℕ) :
    SSet.ι₁ ≫ pointFatJoinStdDeformation.{u} n = 𝟙 _ := by
  let := pointFatJoinCylinder_epi_stdSimplex.{u} n
  apply (cancel_epi (pointFatJoinCylinder (Δ[n] : SSet.{u}))).1
  rw [← SSet.ι₁_comp_assoc, pointFatJoinStdDeformation_onCylinder, ← Category.assoc,
    ι₁_prefixCylinderDeformation, Category.id_comp, Category.comp_id]

private theorem pointFatJoinStdDeformation_onCylinderEndpoint (n : ℕ) (i : Fin 2) :
    ((leftCylinderEndpoint i (Δ[n] : SSet.{u}) ≫ pointFatJoinCylinder (Δ[n] : SSet.{u})) ▷
        (Δ[1] : SSet.{u})) ≫ pointFatJoinStdDeformation n =
      CartesianMonoidalCategory.fst _ _ ≫ leftCylinderEndpoint i (Δ[n] : SSet.{u}) ≫
        pointFatJoinCylinder (Δ[n] : SSet.{u}) := by
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [pointFatJoinCylinder_condition, comp_whiskerRight, Category.assoc,
      pointFatJoinStdDeformation_onPoint, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · rw [comp_whiskerRight, Category.assoc, pointFatJoinStdDeformation_onCylinder,
      ← Category.assoc, upper_prefixCylinderDeformation, Category.assoc]

/-- The descended deformation is constant in time at every vertex of the actual fat join. -/
theorem pointFatJoinStdDeformation_onVertex (n : ℕ) (a : pointFatJoin (Δ[n] : SSet.{u}) _⦋0⦌) :
    (((SSet.const a : (Δ[0] : SSet.{u}) ⟶ pointFatJoin (Δ[n] : SSet.{u}))) ▷
        (Δ[1] : SSet.{u})) ≫ pointFatJoinStdDeformation n =
      CartesianMonoidalCategory.fst _ _ ≫ SSet.const a := by
  let j := pointFatJoinCylinder (Δ[n] : SSet.{u})
  let : Epi j := pointFatJoinCylinder_epi_stdSimplex n
  obtain ⟨⟨τ, σ⟩, h⟩ := CategoryTheory.surjective_of_epi (j.app (op ⦋0⦌)) a
  let i := SSet.stdSimplex.obj₀Equiv τ
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const σ
  have ha : s ≫ leftCylinderEndpoint i (Δ[n] : SSet.{u}) ≫ j = SSet.const a := by
    unfold s
    rw [SSet.const_comp]
    change SSet.const (j.app _ (SSet.stdSimplex.obj₀Equiv.symm i, σ)) = SSet.const a
    rw [Equiv.symm_apply_apply, h]
  rw [← ha, comp_whiskerRight, Category.assoc, pointFatJoinStdDeformation_onCylinderEndpoint,
    CartesianMonoidalCategory.whiskerRight_fst_assoc]

end

end LeanFormalizations.Quasicategories
