module

public import LeanFormalizations.Quasicategories.UndercategoryRelativeLeftFibration
public import LeanFormalizations.Quasicategories.FibrationDuality
public import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Inner-anodyne comparison maps of joined pushouts

A monomorphism joined with a left-anodyne map in the right factor gives an
inner-anodyne map from the joined pushout. Reversing the two factors proves
the right-anodyne case in the left factor, as in HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- Joining a monomorphism with a left-anodyne map in the right factor
gives an inner-anodyne map from the joined pushout. -/
theorem innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne
    {A B K L Q : SSet.{u}} (j : A ⟶ B) (hj : leftAnodyneExtensions j) (k : K ⟶ L) [Mono k]
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) :
    SSet.innerAnodyneExtensions v := by
  intro X Y q hq
  let : SSet.InnerFibration q := (SSet.innerFibration_iff q).2 hq
  exact hasLiftingProperty_of_joinExtensionsRelativeComparison j k q po hs ht
    (fun p ↦ hj _ (leftFibrations_joinExtensionsRelativeComparison k p q))

/-- Joining a right-anodyne map in the left factor with a monomorphism
gives an inner-anodyne map from the joined pushout. -/
theorem innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join
    {A B K L Q : SSet.{u}} (j : A ⟶ B) (hj : rightAnodyneExtensions j) (k : K ⟶ L) [Mono k]
    {s : simplicialJoin A L ⟶ Q} {t : simplicialJoin B K ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)) s t)
    {v : Q ⟶ simplicialJoin B L}
    (hs : s ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k)) :
    SSet.innerAnodyneExtensions v := by
  let F := SSet.opEquivalence.{u}.functor
  let : F.IsEquivalence := inferInstanceAs (SSet.opEquivalence.{u}.functor.IsEquivalence)
  let eAK : F.obj (simplicialJoin A K) ≅ simplicialJoin (F.obj K) (F.obj A) :=
    simplicialJoinOpIso A K
  let eAL : F.obj (simplicialJoin A L) ≅ simplicialJoin (F.obj L) (F.obj A) :=
    simplicialJoinOpIso A L
  let eBK : F.obj (simplicialJoin B K) ≅ simplicialJoin (F.obj K) (F.obj B) :=
    simplicialJoinOpIso B K
  let eBL : F.obj (simplicialJoin B L) ≅ simplicialJoin (F.obj L) (F.obj B) :=
    simplicialJoinOpIso B L
  let s' := eAL.inv ≫ F.map s
  let t' := eBK.inv ≫ F.map t
  let v' := F.map v ≫ eBL.hom
  have hf : F.map (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) ≫ eAL.hom =
      eAK.hom ≫ simplicialJoinBifunctor.map (F.map k ×ₘ 𝟙 (F.obj A)) := by
    have h := simplicialJoinOpIso_naturality (𝟙 A) k
    rw [SSet.opFunctor.map_id] at h
    exact h
  have hg : F.map (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)) ≫ eBK.hom =
      eAK.hom ≫ simplicialJoinBifunctor.map (𝟙 (F.obj K) ×ₘ F.map j) := by
    have h := simplicialJoinOpIso_naturality j (𝟙 K)
    rw [SSet.opFunctor.map_id] at h
    exact h
  have po' : IsPushout (simplicialJoinBifunctor.map (F.map k ×ₘ 𝟙 (F.obj A)))
      (simplicialJoinBifunctor.map (𝟙 (F.obj K) ×ₘ F.map j)) s' t' := by
    refine (po.map F).of_iso eAK eAL eBK (Iso.refl (F.obj Q)) hf hg ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id]
      exact (eAL.hom_inv_id_assoc _).symm
    · rw [Iso.refl_hom, Category.comp_id]
      exact (eBK.hom_inv_id_assoc _).symm
  have hs' : s' ≫ v' = simplicialJoinBifunctor.map (𝟙 (F.obj L) ×ₘ F.map j) := by
    have h := simplicialJoinOpIso_naturality j (𝟙 L)
    rw [SSet.opFunctor.map_id] at h
    change (eAL.inv ≫ F.map s) ≫ (F.map v ≫ eBL.hom) = _
    rw [Category.assoc, ← F.map_comp_assoc, hs]
    exact (congrArg (eAL.inv ≫ ·) h).trans (eAL.inv_hom_id_assoc _)
  have ht' : t' ≫ v' = simplicialJoinBifunctor.map (F.map k ×ₘ 𝟙 (F.obj B)) := by
    have h := simplicialJoinOpIso_naturality (𝟙 B) k
    rw [SSet.opFunctor.map_id] at h
    change (eBK.inv ≫ F.map t) ≫ (F.map v ≫ eBL.hom) = _
    rw [Category.assoc, ← F.map_comp_assoc, ht]
    exact (congrArg (eBK.inv ≫ ·) h).trans (eBK.inv_hom_id_assoc _)
  have hj' : leftAnodyneExtensions (F.map j) := by
    apply (leftAnodyneExtensions_iff_op_rightAnodyneExtensions (F.map j)).2
    intro X Y q hq
    let e : Arrow.mk (F.map (F.map j)) ≅ Arrow.mk j :=
      Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app A) (SSet.opFunctorCompOpFunctorIso.app B)
        (SSet.opFunctorCompOpFunctorIso.hom.naturality j).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_left e q).2 (hj q hq)
  let : Mono (F.map k) := F.map_mono k
  have hv' := innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne (F.map j) hj' (F.map k)
    po' hs' ht'
  intro X Y q hq
  apply (F.hasLiftingProperty_iff_of_isEquivalence v q).1
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk' (F.map v) v' (Iso.refl _) eBL (by simp [v'])) (F.map q)).2
    (hv' (F.map q) ((innerFibrations_iff_op_innerFibrations q).1 hq))

end LeanFormalizations.Quasicategories
