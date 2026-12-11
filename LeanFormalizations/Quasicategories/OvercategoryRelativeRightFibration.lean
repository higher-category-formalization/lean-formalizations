module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Right lifting for relative overcategories

A monomorphism of diagrams induces a right fibration on relative
overcategories over an inner fibration. The join of a right horn with
the diagram monomorphism has an inner-anodyne map from its pushout
into the ambient join, by the reversed orientation of HTT Lemma
2.1.2.3. The overcategory adjunction transfers the resulting lift
back to the relative pullback comparison.

For the analogous relative slice argument, see Brendan Murphy's
[Apache-2.0 atoms-formal development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Right.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Over an inner fibration, relative overcategory restriction along a
simplicial monomorphism has the right lifting property for every right horn. -/
theorem rightFibrations_leftJoinExtensionsRelativeComparison {K L X Y : SSet.{u}}
    (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    rightFibrations (leftJoinExtensionsRelativeComparison k p q) := by
  rintro _ _ _ @⟨n, i, hi⟩
  let j := (SSet.horn.{u} (n + 1) i).ι
  have hj : rightAnodyneExtensions j := by
    intro _ _ _ h
    exact h j (rightHornInclusions.intro i hi)
  let sq := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) j k
  have hAnodyne : SSet.innerAnodyneExtensions sq.ι :=
    innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join j hj k
      sq.isPushout.flip sq.inr_ι sq.inl_ι
  exact hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout j k p q
    sq.isPushout.flip sq.inr_ι sq.inl_ι (hAnodyne q ((SSet.innerFibration_iff q).1 inferInstance))

-- Restrict the edge of the walking arrow to its boundary over the projection to the point.
example :
    rightFibrations (leftJoinExtensionsRelativeComparison (SSet.boundary.{0} 1).ι
      (SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).edge)
      (terminal.from (nerve (Fin 2)))) :=
  rightFibrations_leftJoinExtensionsRelativeComparison _ _ _

end LeanFormalizations.Quasicategories
