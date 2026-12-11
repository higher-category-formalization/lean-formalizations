module

public import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.SmoothMaps

import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Smoothness of simplicial product projections

Products with a fixed simplicial set preserve right anodyne maps by the
Cartesian pushout-product theorem. Consequently every terminal map is smooth,
and base change gives smoothness of both binary product projections.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst snd tensorProductIsBinaryProduct)

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- The map from any simplicial set to the terminal simplicial set is smooth. -/
theorem smoothMaps_terminal_from (X : SSet.{u}) : smoothMaps (terminal.from X) := by
  intro A B i hi
  have productPullback (T : Over (⊤_ SSet.{u})) :
      IsPullback (snd X T.left) (fst X T.left) T.hom (terminal.from X) := by
    rw [terminalIsTerminal.hom_ext T.hom (terminal.from T.left)]
    exact (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct X T.left) terminalIsTerminal).flip
  let comparison : Arrow.mk (X ◁ i.left) ≅
      Arrow.mk ((Over.pullback (terminal.from X)).map i).left :=
    Arrow.isoMk (productPullback A).isoPullback (productPullback B).isoPullback (by
      apply pullback.hom_ext
      · simp [Category.assoc]
      · simp [Category.assoc])
  exact (rightFibrations.llp.arrow_mk_iso_iff comparison).1
    (rightAnodyneExtensions_cartesianPushoutProduct hi
      (.ofIsInitialLeft (curriedTensor _) (initial.to X) i.left initialIsInitial))

/-- The second projection from a product of simplicial sets is smooth. -/
theorem smoothMaps_prod_snd (X Y : SSet.{u}) : smoothMaps (prod.snd : X ⨯ Y ⟶ Y) :=
  smoothMaps_of_isPullback (IsPullback.of_hasBinaryProduct' X Y) (smoothMaps_terminal_from X)

/-- The first projection from a product of simplicial sets is smooth. -/
theorem smoothMaps_prod_fst (X Y : SSet.{u}) : smoothMaps (prod.fst : X ⨯ Y ⟶ X) :=
  smoothMaps_of_isPullback (IsPullback.of_hasBinaryProduct' X Y).flip (smoothMaps_terminal_from Y)

end LeanFormalizations.Quasicategories
