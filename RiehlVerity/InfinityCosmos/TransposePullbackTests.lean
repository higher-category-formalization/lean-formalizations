module

import RiehlVerity.InfinityCosmos.TransposePullback
import RiehlVerity.InfinityCosmos.CotensorRestrictionIsofibration
import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts

/-!
# Probes for the transposed family and its underlying edges
-/

open CategoryTheory SimplicialCategory Bicategory SSet
open scoped Simplicial MonoidalCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.TransposePullbackTests

open HomotopyTwoCategory DiagramLimits AbsoluteLifting TransposePullback

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (A : C) {X : C}

local notation "S" => restriction K A (Iso.hom (β_ Δ[1] Δ[1]))
local notation "R" => restriction K A cospan

theorem fibration : K.isofibrations (show (K.cotensor (Δ[1] ⊗ Δ[1]) A).obj ⟶
    (K.cotensor Λ[2, 2] A).obj from R) := by
  have := TransposePullback.mono.{v}
  exact K.isofibration_cotensor_restrict A cospan

theorem edges (d : of X ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A) :
    ((d ≫ S) ≫ R) ≫ restriction K A horn₂₂.ι₀₂ = (d ≫ R) ≫ restriction K A horn₂₂.ι₁₂ ∧
    ((d ≫ S) ≫ R) ≫ restriction K A horn₂₂.ι₁₂ = (d ≫ R) ≫ restriction K A horn₂₂.ι₀₂ := by
  constructor <;>
    rw [Strict.assoc, Strict.assoc, ← restriction_comp, ← restriction_comp, Strict.assoc,
      ← restriction_comp, row, column] <;> rfl

theorem probes (d : of X ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A)
    (h : ∀ (Z : HomotopyTwoCategory C) (a : Z ⟶ of X) (k : Z ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A),
      Function.Bijective (rightFactor (RightLift.mk d (𝟙 (d ≫ R))) a k))
    (Y : C) (a : of Y ⟶ of X) (k : of Y ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A) :
    Function.Bijective (rightFactor (RightLift.mk (d ≫ S) (𝟙 ((d ≫ S) ≫ R))) a k) :=
  (isAbsKan_iff_bijective_rightFactor _).mp ((TransposePullback.transpose K A d).mp
    ((isAbsKan_iff_bijective_rightFactor _).mpr h)) (of Y) a k

theorem terminal (hA : Limits.IsTerminal A) (d : of X ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A) :
    IsPullbackFamily K A (d ≫ S) := by
  apply (TransposePullback.transpose K A d).mp
  apply (isAbsKan_iff_bijective_rightFactor _).mpr
  intro Y h k
  let := terminalTwoCellUnique K (K.isTerminal_cotensor hA (Δ[1] ⊗ Δ[1])) Y k
    (h ≫ (RightLift.mk d (𝟙 (d ≫ R))).lift)
  let := terminalTwoCellUnique K (K.isTerminal_cotensor hA Λ[2, 2]) Y (k ≫ R) (h ≫ d ≫ R)
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩

end LeanFormalizations.InfinityCosmos.TransposePullbackTests
