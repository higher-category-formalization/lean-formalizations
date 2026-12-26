module

public import LeanFormalizations.Quasicategories.OvercategoryRightFibration
public import LeanFormalizations.Quasicategories.OvercategoryRelativeRightFibration
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction

/-!
# Quasicategories of relative overcategories

[Cisinski, Theorem 3.4.22, printed p. 105](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=121).
The literal target pullback of relative overcategory restriction is a
quasicategory when the target of the inner fibration is a quasicategory.
-/

public section

open CategoryTheory Limits

universe u

namespace LeanFormalizations.Quasicategories

/-- The target of the canonical relative overcategory comparison is a quasicategory. -/
theorem quasicategory_leftJoinExtensionsRelativeTarget {K L X Y : SSet.{u}}
    (k : K ⟶ L) [Mono k] (t : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q]
    [SSet.Quasicategory Y] :
    SSet.Quasicategory (pullback
      (leftJoinExtensionsPostcomp (k ≫ t) q ≫ (leftJoinExtensionsAssocIso k t q).hom)
      (leftJoinExtensionsRestrict k (t ≫ q))) := by
  let : SSet.Quasicategory X := SSet.quasicategory_of_innerFibration q
  let : SSet.Quasicategory (leftJoinExtensions (k ≫ t)) :=
    quasicategory_leftJoinExtensions (k ≫ t)
  let f := leftJoinExtensionsPostcomp (k ≫ t) q ≫ (leftJoinExtensionsAssocIso k t q).hom
  let g := leftJoinExtensionsRestrict k (t ≫ q)
  have hfst : rightFibrations (pullback.fst f g) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback f g).flip
      (rightFibrations_leftJoinExtensionsRestrict_of_mono k (t ≫ q))
  let : SSet.InnerFibration (pullback.fst f g) :=
    ⟨rightFibrations_le_innerFibrations _ hfst⟩
  exact SSet.quasicategory_of_innerFibration (pullback.fst f g)

end LeanFormalizations.Quasicategories
