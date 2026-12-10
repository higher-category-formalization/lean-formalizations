module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Restriction along inner anodyne extensions

The pullback-hom against an inner anodyne extension and an inner fibration has
the right lifting property against monomorphisms. Taking the base to be terminal
gives restriction into a quasicategory. The lifting adjunction used here is
Rezk, *Introduction to Quasicategories*, Proposition 21.5.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace SSet

/-- The pullback-hom against an inner anodyne extension and an inner fibration
has the right lifting property against all monomorphisms. -/
theorem innerAnodyneExtensions.rlp_pullbackObjObjπ
    {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y} [InnerFibration p]
    (hi : innerAnodyneExtensions i) (sq : internalHom.PullbackObjObj i p) :
    (monomorphisms SSet.{u}).rlp sq.π := by
  intro K L j hj
  have : Mono j := hj
  let pushoutSquare := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff pushoutSquare sq]
  exact innerAnodyneExtensions_pushoutObjObjι' pushoutSquare hi p (mem_innerFibrations p)

/-- Precomposition along an inner anodyne extension in a quasicategory has the
right lifting property against all monomorphisms. -/
theorem innerAnodyneExtensions.rlp_pre
    {A B Q : SSet.{u}} {i : A ⟶ B} [Quasicategory Q] (hi : innerAnodyneExtensions i) :
    (monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app Q) := by
  let sq := Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from Q) terminalIsTerminal
  change (monomorphisms SSet.{u}).rlp sq.π
  exact hi.rlp_pullbackObjObjπ sq

-- Restriction from the 2-simplex to the middle horn into the nerve of the walking arrow.
example : (monomorphisms SSet.{0}).rlp
    ((MonoidalClosed.pre (horn.{0} 2 1).ι).app (nerve (Fin 2))) :=
  (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).rlp_pre

end SSet
