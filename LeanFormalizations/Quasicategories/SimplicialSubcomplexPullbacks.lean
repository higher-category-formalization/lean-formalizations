module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Ordinary pullbacks of simplicial subcomplexes

The subcomplex preimage represents the pullback of its inclusion. This
identifies the restriction of a simplicial object to a subcomplex of the
base with ordinary slice base change.
-/

public section

open CategoryTheory Limits

universe u

namespace SSet.Subcomplex

/-- The preimage of a simplicial subcomplex is its ordinary pullback. -/
theorem isPullback_fromPreimage {G S : SSet.{u}} (A : S.Subcomplex) (p : G ⟶ S) :
    IsPullback (A.fromPreimage p) (A.preimage p).ι A.ι p := by
  refine IsPullback.of_isLimit' ⟨A.fromPreimage_ι p⟩ ?_
  have hr (s : PullbackCone A.ι p) : Subcomplex.range s.snd ≤ A.preimage p := by
    rintro d _ ⟨x, rfl⟩
    change p.app d (s.snd.app d x) ∈ A.obj d
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) x
    change (s.fst.app d x).val = p.app d (s.snd.app d x) at h
    rw [← h]
    exact (s.fst.app d x).property
  apply PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.snd (hr s))
  · intro s
    apply (cancel_mono A.ι).1
    rw [Category.assoc, Subcomplex.fromPreimage_ι, Subcomplex.lift_ι_assoc, s.condition]
  · intro s
    exact Subcomplex.lift_ι _ _
  · intro s m _ hm
    apply (cancel_mono (A.preimage p).ι).1
    rw [hm, Subcomplex.lift_ι]

/-- The inclusion-oriented identification of a preimage with the underlying
simplicial set of the ordinary slice pullback. -/
noncomputable def preimageIsoPullback {X S : SSet.{u}} (D : S.Subcomplex) (p : X ⟶ S) :
    (D.preimage p : SSet.{u}) ≅ pullback p D.ι :=
  (D.isPullback_fromPreimage p).flip.isoPullback

@[reassoc (attr := simp)]
theorem preimageIsoPullback_hom_fst {X S : SSet.{u}} (D : S.Subcomplex) (p : X ⟶ S) :
    (D.preimageIsoPullback p).hom ≫ pullback.fst p D.ι = (D.preimage p).ι :=
  (D.isPullback_fromPreimage p).flip.isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem preimageIsoPullback_hom_snd {X S : SSet.{u}} (D : S.Subcomplex) (p : X ⟶ S) :
    (D.preimageIsoPullback p).hom ≫ pullback.snd p D.ι = D.fromPreimage p :=
  (D.isPullback_fromPreimage p).flip.isoPullback_hom_snd

/-- The literal restriction to the preimages is the map induced by ordinary
base change on the simplicial slice. -/
@[reassoc]
theorem preimageIsoPullback_hom_naturality {X Y S : SSet.{u}} (D : S.Subcomplex)
    (p : Y ⟶ S) (r : X ⟶ Y) :
    (D.preimage p).fromPreimage r ≫ (D.preimageIsoPullback p).hom =
      (D.preimageIsoPullback (r ≫ p)).hom ≫
        ((Over.pullback D.ι).map (Over.homMk r rfl : Over.mk (r ≫ p) ⟶ Over.mk p)).left := by
  let comparison : pullback (r ≫ p) D.ι ⟶ pullback p D.ι :=
    pullback.lift (pullback.fst (r ≫ p) D.ι ≫ r) (pullback.snd (r ≫ p) D.ι)
      (by rw [Category.assoc, pullback.condition])
  change _ = (D.preimageIsoPullback (r ≫ p)).hom ≫ comparison
  apply pullback.hom_ext
  · simp [comparison, Category.assoc, preimage_comp]
    exact (preimageIsoPullback_hom_fst_assoc D (r ≫ p) r).symm
  · apply (cancel_mono D.ι).1
    simp [comparison, Category.assoc, preimage_comp]
    exact ((preimageIsoPullback_hom_snd_assoc D (r ≫ p) D.ι).trans
      (D.fromPreimage_ι (r ≫ p))).symm

end SSet.Subcomplex
