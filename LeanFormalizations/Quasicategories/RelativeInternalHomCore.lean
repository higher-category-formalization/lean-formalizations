module

public import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
public import LeanFormalizations.Quasicategories.FunctionSpaceEquivalenceCore
public import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# The core of a relative internal Hom pullback

Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 3.5.12,
second equality. The embedded core is the intersection of the two preimages
of the pointwise cores. The same projections exhibit it as their categorical
pullback. Restriction along the given monomorphism is already an
isofibration, so the proof applies to any postcomposition map between the
two quasicategories.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {A B X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
variable (j : A ⟶ B) [Mono j] (p : X ⟶ Y)

local notation "post" => CategoryTheory.Functor.map (ihom A) p
local notation "res" => NatTrans.app (pre j) Y

/-- The core of the actual relative function object is the pullback of the
three internal-Hom cores, with the two given projections restricted to cores. -/
theorem isPullback_equivalenceCoreMap_relativeIhom :
    IsPullback (equivalenceCoreMap (pullback.fst post res))
      (equivalenceCoreMap (pullback.snd post res))
      (equivalenceCoreMap post) (equivalenceCoreMap res) :=
  isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (IsPullback.of_hasPullback post res) (quasicategoryIsofibrations_pre_of_mono j Y)

/-- The relative equality of Cisinski 3.5.12, as a literal equality of
subcomplexes of the actual internal-Hom pullback. -/
theorem equivalenceCore_relativeIhom_eq_inf_preimage :
    equivalenceCore (pullback post res) =
      (equivalenceCore ((ihom A).obj X)).preimage (pullback.fst post res) ⊓
        (equivalenceCore ((ihom B).obj Y)).preimage (pullback.snd post res) := by
  ext n s
  change s ∈ (equivalenceCore (pullback post res)).obj n ↔
    (pullback.fst post res).app n s ∈ (equivalenceCore ((ihom A).obj X)).obj n ∧
      (pullback.snd post res).app n s ∈ (equivalenceCore ((ihom B).obj Y)).obj n
  constructor
  · intro hs
    exact ⟨((equivalenceCoreMap (pullback.fst post res)).app n ⟨s, hs⟩).property,
      ((equivalenceCoreMap (pullback.snd post res)).app n ⟨s, hs⟩).property⟩
  · rintro ⟨hx, hy⟩
    exact mem_equivalenceCore_of_isPullback (IsPullback.of_hasPullback post res)
      (quasicategoryIsofibrations_pre_of_mono j Y) s hx hy

end LeanFormalizations.Quasicategories
