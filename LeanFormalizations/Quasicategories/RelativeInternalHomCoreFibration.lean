module

public import LeanFormalizations.Quasicategories.RelativeInternalHomCore
public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration

import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks

/-!
# Relative comparison of internal-Hom cores

The Leibniz cotensor is an isofibration. Its core map, followed by the
comparison between the core of the relative object and the pullback of
the cores, gives Cisinski, *Higher Categories and Homotopical Algebra*,
Theorem 3.5.11.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

variable {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y)

local notation "postCore" => equivalenceCoreMap (CategoryTheory.Functor.map (ihom A) p)
local notation "resCore" => equivalenceCoreMap (CategoryTheory.NatTrans.app (pre i) Y)

/-- The actual core comparison induced by restriction along `i` and
postcomposition along `p`, with the pullback of the cores as codomain. -/
noncomputable def relativeIhomCoreComparison :
    (equivalenceCore ((ihom B).obj X) : SSet.{u}) ⟶ pullback postCore resCore :=
  pullback.lift (equivalenceCoreMap ((pre i).app X)) (equivalenceCoreMap ((ihom B).map p)) (by
    change equivalenceCoreFunctor.map ((pre i).app X) ≫ equivalenceCoreFunctor.map ((ihom A).map p) =
      equivalenceCoreFunctor.map ((ihom B).map p) ≫ equivalenceCoreFunctor.map ((pre i).app Y)
    rw [← equivalenceCoreFunctor.map_comp, ← equivalenceCoreFunctor.map_comp, (pre i).naturality p])

/-- The first projection restricts the diagram in the source quasicategory. -/
@[reassoc (attr := simp)]
theorem relativeIhomCoreComparison_fst :
    relativeIhomCoreComparison i p ≫ pullback.fst postCore resCore =
      equivalenceCoreMap ((pre i).app X) :=
  pullback.lift_fst _ _ _

/-- The second projection postcomposes the diagram with the given map. -/
@[reassoc (attr := simp)]
theorem relativeIhomCoreComparison_snd :
    relativeIhomCoreComparison i p ≫ pullback.snd postCore resCore =
      equivalenceCoreMap ((ihom B).map p) :=
  pullback.lift_snd _ _ _

variable [X.Quasicategory] [Y.Quasicategory] [Mono i]

/-- The pullback of cores that is the target of the relative comparison is Kan. -/
theorem kanComplex_relativeIhomCoreTarget :
    (pullback postCore resCore).KanComplex := by
  let : Fibration resCore := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
    (quasicategoryIsofibrations_pre_of_mono i Y)
  let : Fibration (pullback.fst postCore resCore) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback postCore resCore).flip
        ((SSet.modelCategoryQuillen.fibration_iff resCore).1 inferInstance))
  let : (equivalenceCore ((ihom A).obj X) : SSet.{u}).KanComplex := kanComplex_equivalenceCore _
  exact isFibrant_of_fibration (pullback.fst postCore resCore)

/-- For a simplicial monomorphism and a quasicategory isofibration, the
relative comparison of internal-Hom cores is a Kan fibration. -/
theorem fibration_relativeIhomCoreComparison (hp : quasicategoryIsofibrations p) :
    Fibration (relativeIhomCoreComparison i p) := by
  let R := Functor.PullbackObjObj.ofHasPullback internalHom i p
  let : ((internalHom.obj (Opposite.op A)).obj X).Quasicategory :=
    inferInstanceAs ((ihom A).obj X).Quasicategory
  let : R.pt.Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback R.isPullback.flip
      (quasicategoryIsofibrations_pre_of_mono i Y)).1
  let π : (ihom B).obj X ⟶ pullback ((ihom A).map p) ((pre i).app Y) := R.π
  have hπ := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations R.π
    (quasicategoryIsofibrations_leibnizCotensor hp R)
  change Fibration (equivalenceCoreMap π) at hπ
  let e := (isPullback_equivalenceCoreMap_relativeIhom i p).isoPullback
  have hCompare : equivalenceCoreMap π ≫ e.hom = relativeIhomCoreComparison i p := by
    have hFst : π ≫ pullback.fst ((ihom A).map p) ((pre i).app Y) = (pre i).app X := R.π_fst
    have hSnd : π ≫ pullback.snd ((ihom A).map p) ((pre i).app Y) = (ihom B).map p := R.π_snd
    apply pullback.hom_ext
    · rw [Category.assoc, relativeIhomCoreComparison_fst]
      have he := (isPullback_equivalenceCoreMap_relativeIhom i p).isoPullback_hom_fst
      change e.hom ≫ pullback.fst postCore resCore = _ at he
      rw [he]
      change equivalenceCoreFunctor.map π ≫ equivalenceCoreFunctor.map _ = equivalenceCoreFunctor.map _
      rw [← equivalenceCoreFunctor.map_comp, hFst]
    · rw [Category.assoc, relativeIhomCoreComparison_snd]
      have he := (isPullback_equivalenceCoreMap_relativeIhom i p).isoPullback_hom_snd
      change e.hom ≫ pullback.snd postCore resCore = _ at he
      rw [he]
      change equivalenceCoreFunctor.map π ≫ equivalenceCoreFunctor.map _ = equivalenceCoreFunctor.map _
      rw [← equivalenceCoreFunctor.map_comp, hSnd]
  rw [← hCompare, SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
    ((SSet.modelCategoryQuillen.fibration_iff _).1 hπ)
    (MorphismProperty.rlp_of_isIso _ e.hom)

end LeanFormalizations.Quasicategories
