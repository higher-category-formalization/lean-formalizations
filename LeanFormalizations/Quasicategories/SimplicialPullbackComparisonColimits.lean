module

public import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonGluing

import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalEquivalenceSequential
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Colimits of simplicial pullback comparisons

The actual comparison over a fixed simplicial base preserves categorical
equivalence across coproducts and sequential colimits of base tests. This gives
the colimit step in the simplex tests of
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L449-L475).
-/

open CategoryTheory Limits MorphismProperty SSet

public section

universe u v w

namespace LeanFormalizations.Quasicategories

private theorem categoricalEquivalences_stableUnderSequence :
    categoricalEquivalences.{u}.IsStableUnderColimitsOfShape ℕ where
  condition F G cF cG hF hG η hη f fac := by
    let eF := hF.coconePointUniqueUpToIso (colimit.isColimit F)
    let eG := hG.coconePointUniqueUpToIso (colimit.isColimit G)
    let e : Arrow.mk f ≅ Arrow.mk (colimMap η) :=
      Arrow.isoMk eF eG (by
        apply hF.hom_ext
        intro n
        change cF.ι.app n ≫ eF.hom ≫ colimMap η = cF.ι.app n ≫ f ≫ eG.hom
        have hf : cF.ι.app n ≫ eF.hom = colimit.ι F n :=
          hF.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F) n
        have hg : cG.ι.app n ≫ eG.hom = colimit.ι G n :=
          hG.comp_coconePointUniqueUpToIso_hom (colimit.isColimit G) n
        rw [reassoc_of% hf, ι_colimMap, reassoc_of% (fac n), hg])
    exact (categoricalEquivalences.arrow_mk_iso_iff e).2
      (categoricalEquivalences_colimMap_of_sequence η hη)

private theorem categoricalEquivalences_simplicialPullbackComparison_of_isColimit
    {J : Type v} [Category.{w} J] [categoricalEquivalences.{u}.IsStableUnderColimitsOfShape J]
    {X Y Z : SSet.{u}} {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p)
    {D : J ⥤ Over Z} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ j, categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app (D.obj j))) :
    categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app c.pt) := by
  let F := Over.pullback p ⋙ Over.forget X
  let G := Over.pullback r ⋙ Over.forget Y
  let η := simplicialPullbackComparisonNatTrans q comm
  let : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let : (Over.pullback r).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint r
  exact IsStableUnderColimitsOfShape.condition _ _ _ _
    (isColimitOfPreserves F hc) (isColimitOfPreserves G hc) (Functor.whiskerLeft D η) h _
    (fun j ↦ η.naturality (c.ι.app j))

/-- The actual pullback comparison on a coproduct of base tests is a
categorical equivalence if the comparison on every summand is one. -/
theorem categoricalEquivalences_simplicialPullbackComparison_of_isCofan {I : Type u}
    {X Y Z : SSet.{u}} {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p)
    {D : I → Over Z} {c : Cofan D} (hc : IsColimit c)
    (h : ∀ i, categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app (D i))) :
    categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app c.pt) := by
  let : categoricalEquivalences.{u}.IsStableUnderCoproductsOfShape I :=
    IsStableUnderCoproductsOfShape.mk categoricalEquivalences I (by
      intro _ _ _ _ f hf
      exact categoricalEquivalences_sigmaMap f hf)
  exact categoricalEquivalences_simplicialPullbackComparison_of_isColimit q comm hc (fun j ↦ h j.as)

/-- The actual pullback comparison on a sequential colimit of base tests
is a categorical equivalence if the comparison on every stage is one. -/
theorem categoricalEquivalences_simplicialPullbackComparison_of_isColimit_sequence
    {X Y Z : SSet.{u}} {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p)
    {D : ℕ ⥤ Over Z} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ n, categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app (D.obj n))) :
    categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app c.pt) := by
  let : categoricalEquivalences.{u}.IsStableUnderColimitsOfShape ℕ :=
    categoricalEquivalences_stableUnderSequence
  exact categoricalEquivalences_simplicialPullbackComparison_of_isColimit q comm hc h

end LeanFormalizations.Quasicategories
