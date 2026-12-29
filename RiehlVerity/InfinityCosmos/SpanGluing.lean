module

public import LeanFormalizations.InfinityCosmos.GenericArrow
public import LeanFormalizations.InfinityCosmos.SimplicialCotensorMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Gluing spans and cospans

[Elements, Definition 4.3.7](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=125).
The two outer horns give pullbacks of the actual arrow cotensor at
endpoint zero for spans and endpoint one for cospans. The construction
works at arbitrary parameters and uses the chosen cotensors.

Mathlib [horn pushouts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean)
by Joël Riou and Nick Ward (copyright 2025 Joël Riou),
[standard simplices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright 2021 Kim Morrison),
[terminal simplex](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean)
by Joël Riou and Jack McKoen (copyright 2024 Joël Riou),
[pullback cones](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/PullbackCone.lean)
by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne
(copyright 2018 Kim Morrison),
[pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean)
and [transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.SpanGluing

open SimplicialCotensor

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {A X : C} {J L M N : SSet.{v}}

private theorem apply_restrict (S : SimplicialCotensor J A) (T : SimplicialCotensor L A)
    (f : X ⟶ T.obj) (i : J ⟶ L) :
    S.homEquiv X (f ≫ T.restrict S i) = i ≫ T.homEquiv X f := by
  rw [homEquiv_apply, homEquiv_apply, eHomWhiskerRight_comp, eval_restrict_assoc]

/-- A pushout of weights gives a pullback of restrictions, independently
of the choices of the four cotensors. -/
theorem pullback (S : SimplicialCotensor J A) (T : SimplicialCotensor L A)
    (U : SimplicialCotensor M A) (V : SimplicialCotensor N A)
    {i : J ⟶ L} {j : J ⟶ M} {l : L ⟶ N} {r : M ⟶ N} (sq : IsPushout i j l r) :
    IsPullback (V.restrict T l) (V.restrict U r) (T.restrict S i) (U.restrict S j) := by
  have w : V.restrict T l ≫ T.restrict S i = V.restrict U r ≫ U.restrict S j := by
    rw [← restrict_comp, ← restrict_comp, sq.w]
  have glue (s : PullbackCone (T.restrict S i) (U.restrict S j)) :
      ∃ d, l ≫ d = T.homEquiv s.pt s.fst ∧ r ≫ d = U.homEquiv s.pt s.snd := by
    apply sq.exists_desc
    rw [← apply_restrict S, ← apply_restrict S, s.condition]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s ↦ (V.homEquiv s.pt).symm (glue s).choose) ?_ ?_ ?_)
  · intro s
    apply (T.homEquiv s.pt).injective
    rw [apply_restrict, Equiv.apply_symm_apply, (glue s).choose_spec.1]
  · intro s
    apply (U.homEquiv s.pt).injective
    rw [apply_restrict, Equiv.apply_symm_apply, (glue s).choose_spec.2]
  · intro s d h₁ h₂
    apply (V.homEquiv s.pt).eq_symm_apply.mpr
    apply sq.hom_ext
    · rw [← apply_restrict T, h₁, (glue s).choose_spec.1]
    · rw [← apply_restrict U, h₂, (glue s).choose_spec.2]

variable (K : InfinityCosmos C) (A : C)

local notation "I" => K.cotensor Δ[1] A
local notation "S" => K.cotensor Λ[2, 0] A
local notation "R" => K.cotensor Λ[2, 2] A

/-- A span consists of two arrows with common domain. -/
theorem span :
    IsPullback ((S).restrict (I) horn₂₀.ι₀₁) ((S).restrict (I) horn₂₀.ι₀₂)
      ((I).intervalEndpoint 0) ((I).intervalEndpoint 0) := by
  let e :=
    stdSimplex.isTerminalObj₀.{v}.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  apply pullback (unit A) (I) (I) (S)
  exact horn₂₀.isPushout.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [stdSimplex.δ_one_eq_const]) (by simp [stdSimplex.δ_one_eq_const])
    (by simp) (by simp)

/-- A cospan consists of two arrows with common codomain. -/
theorem cospan :
    IsPullback ((R).restrict (I) horn₂₂.ι₀₂) ((R).restrict (I) horn₂₂.ι₁₂)
      ((I).intervalEndpoint 1) ((I).intervalEndpoint 1) := by
  let e :=
    stdSimplex.isTerminalObj₀.{v}.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  apply pullback (unit A) (I) (I) (R)
  exact horn₂₂.isPushout.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [stdSimplex.δ_zero_eq_const]) (by simp [stdSimplex.δ_zero_eq_const])
    (by simp) (by simp)

end
end LeanFormalizations.InfinityCosmos.SpanGluing
