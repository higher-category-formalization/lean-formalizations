module

public import LeanFormalizations.Quasicategories.PointFatJoinAdjunction
public import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Actual connected colimits of the fat point join

The fat point join is left adjoint under the point. For a connected
diagram the underlying simplicial sets compute the colimit, so its
underlying functor sends a supplied pushout to the pushout with the
actual images of both legs. The fat-to-ordinary comparison preserves
the same distinguished point. See Lurie, HTT Definition 4.2.1.1 and
Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories

/-- The actual fat point join as a functor to simplicial sets. -/
@[expose, reducible]
noncomputable def pointFatJoinFunctor : SSet.{u} ⥤ SSet.{u} :=
  pointFatJoinUnderLeft ⋙ Under.forget (Δ[0] : SSet.{u})

/-- The underlying fat point join preserves connected colimits. -/
theorem pointFatJoinFunctor_preservesConnectedColimits (J : Type v) [Category.{w} J]
    [IsConnected J] :
    PreservesColimitsOfShape J pointFatJoinFunctor.{u} := by
  let : PreservesColimitsOfSize.{w, v} pointFatJoinUnderLeft.{u} :=
    pointFatJoinUnderLeft_preservesColimits
  infer_instance

/-- The fat point join sends a supplied pushout to the pushout of its actual maps. -/
theorem isPushout_pointFatJoinMap {A B C P : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}
    (h : IsPushout f g i j) :
    IsPushout (pointFatJoinMap f) (pointFatJoinMap g) (pointFatJoinMap i) (pointFatJoinMap j) := by
  let : PreservesColimitsOfShape WalkingSpan pointFatJoinFunctor.{u} :=
    pointFatJoinFunctor_preservesConnectedColimits WalkingSpan
  exact IsPushout.map pointFatJoinFunctor h

/-- The actual fat-to-ordinary comparison is natural under the distinguished point. -/
@[expose]
noncomputable def pointFatJoinComparisonUnderNatTrans :
    pointFatJoinUnderLeft.{u} ⟶ simplicialJoinUnderLeft (Δ[0] : SSet.{u}) where
  app T := Under.homMk (pointFatJoinComparison T) (pointFatJoinComparison_onPoint T)
  naturality _ _ f := by
    ext : 1
    exact pointFatJoinComparison_naturality f

end LeanFormalizations.Quasicategories
