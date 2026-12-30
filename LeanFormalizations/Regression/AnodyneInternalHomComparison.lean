module

import LeanFormalizations.Quasicategories.AnodyneInternalHomComparison

open CategoryTheory MonoidalCategory MonoidalClosed HomotopicalAlgebra Limits
open MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.Cisinski317

/-- The ordinary imported module retains the original arbitrary pullback
and actual Kan fibration assumptions, not merely the terminal-base case. -/
example {K L X Y : SSet.{u}} {i : K ⟶ L} (hi : anodyneExtensions i)
    {p : X ⟶ Y} [Fibration p]
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) :
    (monomorphisms SSet.{u}).rlp sq.π :=
  rlp_monomorphisms_internalHomComparison_of_anodyne hi sq

example {K L X Y : SSet.{u}} {i : K ⟶ L} (hi : anodyneExtensions i)
    {p : X ⟶ Y} [Fibration p] :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift ((pre i).app X) ((ihom L).map p)
        (MonoidalClosed.pre_comm_ihom_map i p)) :=
  rlp_monomorphisms_canonicalInternalHomComparison_of_anodyne hi

/-! Moving tests retain the original arbitrary fibration, including a
non-Kan base. Distinct outer horns of the same standard simplex are used;
the target's two projections are checked on both actual arms. -/

section Tests

example {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift ((pre (horn 2 (0 : Fin 3)).ι).app X)
        ((ihom (Δ[2] : SSet.{u})).map p)
        (MonoidalClosed.pre_comm_ihom_map (horn 2 (0 : Fin 3)).ι p)) :=
  rlp_monomorphisms_canonicalInternalHomComparison_of_anodyne
    (anodyneExtensions.horn_ι (0 : Fin 3))

example {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift ((pre (horn 2 (2 : Fin 3)).ι).app X)
        ((ihom (Δ[2] : SSet.{u})).map p)
        (MonoidalClosed.pre_comm_ihom_map (horn 2 (2 : Fin 3)).ι p)) :=
  rlp_monomorphisms_canonicalInternalHomComparison_of_anodyne
    (anodyneExtensions.horn_ι (2 : Fin 3))

example {X : SSet.{u}} (p : X ⟶ (Δ[1] : SSet.{u})) [Fibration p]
    (k : Fin 3) :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift ((pre (horn 2 k).ι).app X) ((ihom (Δ[2] : SSet.{u})).map p)
        (MonoidalClosed.pre_comm_ihom_map (horn 2 k).ι p)) :=
  rlp_monomorphisms_canonicalInternalHomComparison_of_anodyne
    (anodyneExtensions.horn_ι k)

example {X Y : SSet.{u}} (p : X ⟶ Y) (k : Fin 3) :
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (horn 2 k).ι p).π ≫
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (horn 2 k).ι p).fst =
        (pre (horn 2 k).ι).app X :=
  (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (horn 2 k).ι p).π_fst

example {X Y : SSet.{u}} (p : X ⟶ Y) (k : Fin 3) :
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (horn 2 k).ι p).π ≫
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (horn 2 k).ι p).snd =
        (ihom (Δ[2] : SSet.{u})).map p :=
  (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (horn 2 k).ι p).π_snd

end Tests

end LeanFormalizations.Quasicategories.Cisinski317
