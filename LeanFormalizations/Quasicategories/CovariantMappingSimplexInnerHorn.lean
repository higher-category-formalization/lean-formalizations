module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexGluing
public import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonGluing

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Inner-horn pullbacks of covariant mapping simplices

The inner-horn argument in [HTT Proposition 3.3.1.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=223)
uses a product with the final fiber of a contravariant mapping simplex. In the
covariant form the product is with the initial fiber. Categorical equivalences
on the total spaces and on the horn pullbacks transfer the result to the target
of a mapping-simplex comparison.
-/

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- An inner horn of the standard base of a covariant mapping simplex pulls
back to an inner anodyne inclusion. -/
theorem innerAnodyneExtensions_covariantMappingSimplex_horn {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) (i : Fin (n + 2)) (hi : 0 < i)
    (hiLast : i < Fin.last (n + 1)) :
    innerAnodyneExtensions (pullback.fst (covariantMappingSimplexProjection A)
      (horn (n + 1) i).ι) := by
  let j := (horn.{u} (n + 1) i).ι
  have hface : stdSimplex.face {0}ᶜ ≤ Subcomplex.range j := by
    intro d z hz
    exact ⟨⟨z, face_le_horn 0 i hi.ne d hz⟩, rfl⟩
  have square := isPushout_covariantMappingSimplex_of_face_zero_le_range A j hface
  exact innerAnodyneExtensions.of_isPushout square
    ((innerAnodyneExtensions.horn_ι hi hiLast).whiskerLeft (A.obj 0))

/-- Transfer the inner-horn categorical equivalence to the target of a
mapping-simplex comparison which is a categorical equivalence both on the
total space and after pullback over that horn. -/
theorem categoricalEquivalences_pullback_innerHorn_of_covariantMappingSimplexComparison
    {n : ℕ} {A : Fin (n + 2) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n + 1]}
    (q : covariantMappingSimplex A ⟶ X) (overBase : q ≫ p = covariantMappingSimplexProjection A)
    (i : Fin (n + 2)) (hi : 0 < i) (hiLast : i < Fin.last (n + 1))
    (hq : categoricalEquivalences q)
    (hHorn : categoricalEquivalences ((simplicialPullbackComparisonNatTrans q overBase).app
      (Over.mk (horn (n + 1) i).ι))) :
    categoricalEquivalences (pullback.fst p (horn (n + 1) i).ι) := by
  let j := (horn.{u} (n + 1) i).ι
  let projection := covariantMappingSimplexProjection A
  let comparison := (simplicialPullbackComparisonNatTrans q overBase).app (Over.mk j)
  let sourceSwap := (pullbackSymmetry projection j).hom
  let targetSwap := (pullbackSymmetry j p).hom
  have hComparison : comparison ≫ pullback.snd j p = pullback.snd j projection ≫ q :=
    simplicialPullbackComparisonNatTrans_app_snd q overBase (Over.mk j)
  have hSquare : (sourceSwap ≫ comparison ≫ targetSwap) ≫ pullback.fst p j =
      pullback.fst projection j ≫ q := by
    simp only [Category.assoc, targetSwap, pullbackSymmetry_hom_comp_fst, hComparison]
    rw [← Category.assoc, show sourceSwap ≫ pullback.snd j projection = pullback.fst projection j
      from pullbackSymmetry_hom_comp_snd _ _]
  refine categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso sourceSwap)
    (categoricalEquivalences.comp_mem _ _ hHorn (categoricalEquivalences.of_isIso targetSwap))) ?_
  rw [hSquare]
  exact categoricalEquivalences.comp_mem _ _
    (innerAnodyneExtensions_covariantMappingSimplex_horn A i hi hiLast).categoricalEquivalence hq

end LeanFormalizations.Quasicategories
