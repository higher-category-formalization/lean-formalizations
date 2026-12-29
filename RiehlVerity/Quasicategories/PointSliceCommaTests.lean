module

import RiehlVerity.Quasicategories.PointSliceComma
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# D.6.6 on the walking arrow

Use the overcategory of 1 and the undercategory of 0, so that each free
endpoint ranges over the walking arrow.
-/

open CategoryTheory Limits SSet MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.PointSliceCommaTests

open CommaHomotopyComparison

private abbrev I := nerve (Fin 2)
private abbrev x : I _⦋0⦌ := nerveEquiv.symm 0
private abbrev y : I _⦋0⦌ := nerveEquiv.symm 1
local notation "l" => (SSet.const x : Δ[0] ⟶ I)
local notation "r" => (SSet.const y : Δ[0] ⟶ I)

private local instance : (Δ[0] : SSet.{0}).Quasicategory where
  hornFilling' _ _ _ _ _ := ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem over :
    (leftJoinExtensions r).Quasicategory ∧ (comma (𝟙 I) r).Quasicategory ∧
      ∃ f : leftJoinExtensions r ⟶ comma (𝟙 I) r, categoricalEquivalences f ∧
        f ≫ pullback.fst (𝟙 I ⊗ₘ r) (arrowEndpoints I) ≫ fst I Δ[0] =
          leftJoinExtensionsProjection r :=
  ⟨quasicategory_leftJoinExtensions _, comma_quasicategory _ _, PointSlice.over y,
    PointSlice.over_equivalence y, PointSlice.over_projection y⟩

private theorem under :
    (joinExtensions l).Quasicategory ∧ (comma l (𝟙 I)).Quasicategory ∧
      ∃ f : joinExtensions l ⟶ comma l (𝟙 I), categoricalEquivalences f ∧
        f ≫ pullback.fst (l ⊗ₘ 𝟙 I) (arrowEndpoints I) ≫ snd Δ[0] I =
          joinExtensionsProjection l :=
  ⟨quasicategory_joinExtensions _, comma_quasicategory _ _, PointSlice.under x,
    PointSlice.under_equivalence x, PointSlice.under_projection x⟩

end LeanFormalizations.Quasicategories.PointSliceCommaTests
