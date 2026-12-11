module

public import LeanFormalizations.Quasicategories.OvercategoryRelativeFiber
public import LeanFormalizations.Quasicategories.ConeFibersPushouts
public import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
public import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Relative projections along left-anodyne restrictions

Over an inner fibration, relative overcategory restriction along a left
anodyne map lifts against all simplicial monomorphisms. When the inclusion
has a retraction and the image diagram factors through it, the relative
projection after restriction is compared by a pullback along a map with a
section. Trivial Kan lifting then transfers in both directions.

This is the restriction step for comparing the two coherent interval
endpoints in the strict slice fiber of HTT Proposition 2.4.2.4.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- Over an inner fibration, left-anodyne diagram restriction gives trivial
lifting for the actual relative overcategory comparison. -/
theorem rlp_monomorphisms_leftJoinExtensionsRelativeComparison_of_leftAnodyne
    {K L X Y : SSet.{u}} (k : K ⟶ L) (hk : leftAnodyneExtensions k)
    (p : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeComparison k p q) := by
  intro A B j hj
  let : Mono j := hj
  let sq := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) j k
  exact hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout j k p q
    sq.isPushout.flip sq.inr_ι sq.inl_ι
    (innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne k hk j
      sq.isPushout sq.inl_ι sq.inr_ι q ((SSet.innerFibration_iff q).1 inferInstance))

/-- Base change along a split epimorphism preserves and reflects
trivial Kan lifting. -/
theorem rlp_monomorphisms_iff_of_split_baseChange
    {X Y Z P : SSet.{u}} {p : X ⟶ Y} {b : Z ⟶ Y} {a : P ⟶ X} {p' : P ⟶ Z}
    (pb : IsPullback a p' p b) (s : Y ⟶ Z) (hs : s ≫ b = 𝟙 Y) :
    (monomorphisms SSet.{u}).rlp p ↔ (monomorphisms SSet.{u}).rlp p' := by
  refine ⟨(monomorphisms SSet.{u}).rlp.of_isPullback pb, ?_⟩
  intro h A B i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have w : f ≫ p = (i ≫ g ≫ s) ≫ b := by
    rw [sq.w, Category.assoc, Category.assoc, hs, Category.comp_id]
  let u := pb.lift f (i ≫ g ≫ s) w
  let down : CommSq u i p' (g ≫ s) := ⟨pb.lift_snd _ _ _⟩
  obtain ⟨l⟩ := ((h i hi).sq_hasLift down).exists_lift
  apply CommSq.HasLift.mk'
  refine ⟨l.l ≫ a, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, pb.lift_fst]
  · rw [Category.assoc, pb.w, ← Category.assoc, l.fac_right, Category.assoc, hs, Category.comp_id]

private theorem rlp_monomorphisms_of_trivial_first {X Y Z : SSet.{u}} (q : X ⟶ Y) (p : Y ⟶ Z)
    (hq : (monomorphisms SSet.{u}).rlp q) (hqp : (monomorphisms SSet.{u}).rlp (q ≫ p)) :
    (monomorphisms SSet.{u}).rlp p := by
  intro A B i hi
  refine ⟨fun {a g} sq ↦ ?_⟩
  let start : CommSq (initial.to X) (initial.to A) q a := ⟨initial.hom_ext _ _⟩
  have monoInit : Mono (initial.to A) := by
    apply (NatTrans.mono_iff_mono_app (initial.to A)).2
    intro d
    apply (CategoryTheory.mono_iff_injective _).2
    have ini : IsInitial ((⊥_ SSet.{u}).obj d) :=
      IsInitial.isInitialObj ((evaluation _ (Type u)).obj d) _ initialIsInitial
    have empty := (Types.initial_iff_empty _).1 ⟨ini⟩
    exact fun x _ _ ↦ (empty.false x).elim
  obtain ⟨k⟩ := ((hq (initial.to A) monoInit).sq_hasLift start).exists_lift
  let over : CommSq k.l i (q ≫ p) g :=
    ⟨by rw [← Category.assoc, k.fac_right, sq.w]⟩
  obtain ⟨l⟩ := ((hqp i hi).sq_hasLift over).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ q, by rw [← Category.assoc, l.fac_left, k.fac_right],
    (Category.assoc _ _ _).trans l.fac_right⟩

private theorem restrictTo_comp_retraction {K L Y : SSet.{u}}
    (k : K ⟶ L) (r : L ⟶ K) (h : k ≫ r = 𝟙 K)
    {a : K ⟶ Y} {b : L ⟶ Y} (hr : r ≫ a = b) (hk : k ≫ b = a) :
    leftJoinExtensionsRestrictTo r hr ≫ leftJoinExtensionsRestrictTo k hk = 𝟙 (leftJoinExtensions a) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro v
  apply Under.UnderMorphism.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, leftJoinExtensionsRestrictTo_app_right]
  let T := SSet.stdSimplex.obj d.unop
  let f : simplicialJoin T K ⟶ Y := v.right
  change simplicialJoinBifunctor.map (𝟙 T ×ₘ k) ≫ simplicialJoinBifunctor.map (𝟙 T ×ₘ r) ≫ f = f
  rw [← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp, Category.id_comp, h]
  exact (congrArg (· ≫ f) (simplicialJoinBifunctor.map_id (T, K))).trans (Category.id_comp f)

private theorem pullback_transport_fst {T X Y : SSet.{u}}
    (q : X ⟶ Y) {a b : T ⟶ Y} (h : a = b) :
    eqToHom (congrArg (fun z : T ⟶ Y ↦ pullback q z) h) ≫ pullback.fst q b = pullback.fst q a := by
  subst b
  simp

private theorem pullback_transport_snd {T X Y : SSet.{u}}
    (q : X ⟶ Y) {a b : T ⟶ Y} (h : a = b) :
    eqToHom (congrArg (fun z : T ⟶ Y ↦ pullback q z) h) ≫ pullback.snd q b = pullback.snd q a := by
  subst b
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a left-anodyne retract preserves and reflects trivial
lifting of the relative projection when the image diagram factors through
the retraction. -/
theorem rlp_monomorphisms_leftJoinExtensionsRelativeProjection_iff_of_retract
    {K L X Y : SSet.{u}}
    (k : K ⟶ L) (hk : leftAnodyneExtensions k) (r : L ⟶ K) (hkr : k ≫ r = 𝟙 K)
    (p : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q]
    (hr : r ≫ (k ≫ p) ≫ q = p ≫ q) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection p q) ↔
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection (k ≫ p) q) := by
  let W := leftJoinExtensions (p ≫ q)
  let v := leftJoinExtensionsPostcomp (k ≫ p) q
  let e := leftJoinExtensionsAssocIso k p q
  let t := leftJoinExtensionsRestrictTo k (Category.assoc k p q).symm
  let s := leftJoinExtensionsRestrictTo r hr
  let t' := leftJoinExtensionsRestrict k (p ≫ q)
  have hST : s ≫ t = 𝟙 _ := restrictTo_comp_retraction k r hkr hr (Category.assoc k p q).symm
  have ht : t' ≫ e.inv = t := by
    change t' ≫ e.inv = t' ≫ eqToHom (congrArg leftJoinExtensions (Category.assoc k p q).symm)
    apply congrArg (t' ≫ ·)
    apply (cancel_mono e.hom).1
    rw [Iso.inv_hom_id, show e.hom = _ from leftJoinExtensionsAssocIso_hom_eqToHom k p q,
      eqToHom_trans, eqToHom_refl]
  let pb : IsPullback (pullback.fst (v ≫ e.hom) t') (pullback.snd (v ≫ e.hom) t') v t :=
    (IsPullback.of_hasPullback (v ≫ e.hom) t').of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp) (by simp) (by simp) (by simpa using ht)
  let j := leftJoinExtensionsRelativeComparison k p q ≫ pb.isoPullback.hom
  let u := leftJoinExtensionsRelativeFiberProjection (k ≫ p) q t
  have hj : (monomorphisms SSet.{u}).rlp j :=
    (monomorphisms SSet.{u}).rlp.comp_mem _ _
      (rlp_monomorphisms_leftJoinExtensionsRelativeComparison_of_leftAnodyne k hk p q)
      (rlp_of_isIso _ _)
  let b := leftJoinExtensionsProjection (p ≫ q)
  let b' := leftJoinExtensionsProjection ((k ≫ p) ≫ q)
  have htb : t ≫ b' = b := leftJoinExtensionsRestrictTo_projection k (Category.assoc k p q).symm
  have hsb : s ≫ b = b' := leftJoinExtensionsRestrictTo_projection r hr
  have hApp : j ≫ u ≫ eqToHom (congrArg (fun z : W ⟶ Y ↦ pullback q z) htb) = leftJoinExtensionsRelativeProjection p q := by
    have hj₁ : j ≫ pullback.fst v t = leftJoinExtensionsRestrict k p := by
      dsimp only [j]
      rw [Category.assoc, pb.isoPullback_hom_fst, leftJoinExtensionsRelativeComparison_fst]
    have hj₂ : j ≫ pullback.snd v t = leftJoinExtensionsPostcomp p q := by
      dsimp only [j]
      rw [Category.assoc, pb.isoPullback_hom_snd, leftJoinExtensionsRelativeComparison_snd]
    let h := eqToHom (congrArg (fun z : W ⟶ Y ↦ pullback q z) htb)
    apply pullback.hom_ext
    · change (j ≫ u ≫ h) ≫ pullback.fst q b =
        leftJoinExtensionsRelativeProjection p q ≫ pullback.fst q b
      calc
        _ = j ≫ (u ≫ (h ≫ pullback.fst q b)) := by simp only [Category.assoc]
        _ = j ≫ (u ≫ pullback.fst q (t ≫ b')) :=
          congrArg (fun v ↦ j ≫ u ≫ v) (pullback_transport_fst q htb)
        _ = (j ≫ pullback.fst v t) ≫ leftJoinExtensionsProjection (k ≫ p) := by
          rw [leftJoinExtensionsRelativeFiberProjection_fst]
          exact (Category.assoc j (pullback.fst v t) (leftJoinExtensionsProjection (k ≫ p))).symm
        _ = _ := by
          rw [hj₁, leftJoinExtensionsRestrict_projection, leftJoinExtensionsRelativeProjection_fst]
    · change (j ≫ u ≫ h) ≫ pullback.snd q b =
        leftJoinExtensionsRelativeProjection p q ≫ pullback.snd q b
      calc
        _ = j ≫ (u ≫ (h ≫ pullback.snd q b)) := by simp only [Category.assoc]
        _ = j ≫ (u ≫ pullback.snd q (t ≫ b')) :=
          congrArg (fun v ↦ j ≫ u ≫ v) (pullback_transport_snd q htb)
        _ = j ≫ pullback.snd v t :=
          congrArg (j ≫ ·) (leftJoinExtensionsRelativeFiberProjection_snd (k ≫ p) q t)
        _ = _ := by
          rw [hj₂, leftJoinExtensionsRelativeProjection_snd]
  obtain ⟨m, hm₁, hm₂, hPB⟩ :=
    isPullback_leftJoinExtensionsRelativeFiberProjection (k ≫ p) q t
  let sec : pullback q b' ⟶ pullback q (t ≫ b') :=
    pullback.lift (pullback.fst q b') (pullback.snd q b' ≫ s)
      ((pullback.condition (f := q) (g := b')).trans (by simp only [Category.assoc, htb, hsb]))
  have hsec : sec ≫ m = 𝟙 _ := by
    apply pullback.hom_ext
    · change (sec ≫ m) ≫ pullback.fst q b' = 𝟙 _ ≫ pullback.fst q b'
      calc
        _ = sec ≫ pullback.fst q (t ≫ b') :=
          (Category.assoc _ _ _).trans (congrArg (sec ≫ ·) hm₁)
        _ = _ := by simp only [sec, pullback.lift_fst, Category.id_comp]
    · change (sec ≫ m) ≫ pullback.snd q b' = 𝟙 _ ≫ pullback.snd q b'
      calc
        _ = (sec ≫ pullback.snd q (t ≫ b')) ≫ t := by
          exact (Category.assoc _ _ _).trans
            ((congrArg (sec ≫ ·) hm₂).trans (Category.assoc _ _ _).symm)
        _ = _ := by simp only [sec, pullback.lift_snd, Category.assoc, hST, Category.comp_id, Category.id_comp]
  have hu := rlp_monomorphisms_iff_of_split_baseChange hPB sec hsec
  have happ : (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection p q) ↔
      (monomorphisms SSet.{u}).rlp (j ≫ u) := by
    rw [← hApp, ← Category.assoc]
    exact ((monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso _ _)
  exact happ.trans (⟨fun h ↦ hu.2 (rlp_monomorphisms_of_trivial_first j u hj h),
    fun h ↦ (monomorphisms SSet.{u}).rlp.comp_mem j u hj (hu.1 h)⟩)

end LeanFormalizations.Quasicategories
