module

public import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison

import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Invariance of simplicial slices under ambient categorical equivalences

The second assertion of [HTT Proposition 1.2.9.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
concerns the map of overcategories induced by postcomposition. Remark 1.2.9.5
gives the dual construction with the diagram on the left. Here we prove both
invariance statements for the actual join extensions and the restriction test
`SSet.categoricalEquivalences`. Identifying this test with equivalence of
H-enriched homotopy categories via realization (HTT 1.1.5.14) is separate.

The fixed-factor joins carry monomorphisms to maps under the diagram shape
whose underlying maps are monomorphisms. Their right adjoints therefore
preserve trivial fibrations. Brown's lemma applies under the original shape,
so no fibrancy or nonemptiness condition on that shape is needed.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace SSet

private theorem hasLiftingProperty_under_of_right {K : SSet.{u}} {A B X Y : Under K}
    (i : A ⟶ B) (p : X ⟶ Y) (h : HasLiftingProperty i.right p.right) :
    HasLiftingProperty i p := by
  constructor
  intro a b sq
  have t : CommSq a.right i.right p.right b.right := sq.map (Under.forget K)
  have w : B.hom ≫ t.lift = X.hom := by
    rw [← Under.w i, Category.assoc, t.fac_left, Under.w]
  exact CommSq.HasLift.mk' ⟨Under.homMk t.lift w,
    Under.UnderMorphism.ext t.fac_left, Under.UnderMorphism.ext t.fac_right⟩

/-- A right adjoint out of `Under K` preserves categorical equivalences
between quasicategories if its left adjoint sends each monomorphism to a
map whose underlying simplicial map is a monomorphism. -/
theorem categoricalEquivalences_map_under_of_adjunction
    {K : SSet.{u}} {L : SSet.{u} ⥤ Under K} {R : Under K ⥤ SSet.{u}} (adj : L ⊣ R)
    (hL : ∀ {X Y : SSet.{u}} (j : X ⟶ Y) [Mono j], Mono (L.map j).right)
    {A B : Under K} [A.right.Quasicategory] [B.right.Quasicategory] (f : A ⟶ B)
    (hf : categoricalEquivalences f.right) : categoricalEquivalences (R.map f) := by
  refine categoricalEquivalences_map_under R ?_ f hf
  intro U V _ _ g hg
  apply categoricalEquivalence_of_rlp_monomorphisms
  intro X Y j hj
  let : Mono j := hj
  apply (adj.hasLiftingProperty_iff j g).1
  exact hasLiftingProperty_under_of_right (L.map j) g (hg _ (hL j))

end SSet

namespace LeanFormalizations.Quasicategories

/-- Postcomposition with a categorical equivalence of quasicategories
induces a categorical equivalence of overcategories for every diagram. -/
theorem categoricalEquivalences_leftJoinExtensionsPostcomp
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : K ⟶ C) (q : C ⟶ D) (hq : SSet.categoricalEquivalences q) :
    SSet.categoricalEquivalences (leftJoinExtensionsPostcomp p q) := by
  let : (Under.mk p).right.Quasicategory := inferInstanceAs C.Quasicategory
  let : (Under.mk (p ≫ q)).right.Quasicategory := inferInstanceAs D.Quasicategory
  exact SSet.categoricalEquivalences_map_under_of_adjunction
    (simplicialJoinUnderRightAdjunction K) (fun j _ ↦ simplicialJoin_map_mono j (𝟙 K))
    (Under.homMk q rfl : Under.mk p ⟶ Under.mk (p ≫ q)) hq

/-- Postcomposition with a categorical equivalence of quasicategories
induces a categorical equivalence of undercategories for every diagram. -/
theorem categoricalEquivalences_joinExtensionsPostcomp
    {K C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : K ⟶ C) (q : C ⟶ D) (hq : SSet.categoricalEquivalences q) :
    SSet.categoricalEquivalences (joinExtensionsPostcomp p q) := by
  let : (Under.mk p).right.Quasicategory := inferInstanceAs C.Quasicategory
  let : (Under.mk (p ≫ q)).right.Quasicategory := inferInstanceAs D.Quasicategory
  exact SSet.categoricalEquivalences_map_under_of_adjunction
    (simplicialJoinUnderLeftAdjunction K) (fun j _ ↦ simplicialJoin_map_mono (𝟙 K) j)
    (Under.homMk q rfl : Under.mk p ⟶ Under.mk (p ≫ q)) hq

end LeanFormalizations.Quasicategories
