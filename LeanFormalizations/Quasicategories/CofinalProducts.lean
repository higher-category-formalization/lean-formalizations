module

public import LeanFormalizations.Quasicategories.CofinalComposition
public import LeanFormalizations.Quasicategories.OneSidedAnodyneProducts

/-!
# Products with a cofinal simplicial map

[HTT Corollary 4.1.1.13](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L272-L283)
(April 2017, printed p. 228) follows by factoring a cofinal map into a
right-anodyne map and a trivial fibration. The fixed product factor preserves
both classes, so their composite is cofinal. No quasicategory is required.
-/

public section

open CategoryTheory MonoidalCategory MorphismProperty

universe u

namespace LeanFormalizations.Quasicategories

variable {A B : SSet.{u}} {i : A ⟶ B}

/-- HTT Corollary 4.1.1.13: `K × A ⟶ K × B` is cofinal for every cofinal `A ⟶ B`. -/
theorem IsRightCofinal.whiskerLeft (hi : IsRightCofinal i) (K : SSet.{u}) :
    IsRightCofinal (K ◁ i) := by
  let F := factorizationData rightAnodyneExtensions rightFibrations i
  have hp := (isRightCofinal_iff_rlp_rightFactor i F).1 hi
  rw [← F.fac, whiskerLeft_comp]
  refine (isRightCofinal_of_rightAnodyne (rightAnodyneExtensions.whiskerLeft F.hi K)).comp
    (isRightCofinal_of_rlp_monomorphisms ?_)
  exact (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_whiskerLeft_snd F.p K) hp

end LeanFormalizations.Quasicategories
