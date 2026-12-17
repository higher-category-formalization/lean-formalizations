module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Limits.Shapes.Products

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Strict extensions of left fibrations across coproducts

A left fibration over a coproduct decomposes into the pullbacks along its
summands. Componentwise extensions assemble to an exact extension along the
coproduct map. This is the coproduct step for the simultaneous successor
attachments in the proof of Hebestreit–Heuts–Ruit, Proposition 5.8, using the
presentation of inner anodynes by pushouts of coproducts of inner horns.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe v u

private theorem types_isColimit_cofan_iff_isPullback {I : Type v}
    {E B : I → Type u} {X Y : Type u} (p : ∀ i, E i ⟶ B i)
    (e : ∀ i, E i ⟶ X) (b : ∀ i, B i ⟶ Y) (q : X ⟶ Y)
    (w : ∀ i, e i ≫ q = p i ≫ b i) (hB : IsColimit (Cofan.mk Y b)) :
    Nonempty (IsColimit (Cofan.mk X e)) ↔ ∀ i, IsPullback (e i) (p i) q (b i) := by
  have w' (i) (a : E i) : q (e i a) = b i (p i a) :=
    ConcreteCategory.congr_hom (w i) a
  have hinj (i) : Function.Injective (b i) := Cofan.inj_injective_of_isColimit hB i
  constructor
  · rintro ⟨hE⟩ i
    refine (Types.isPullback_iff _ _ _ _).2 ⟨w i, ?_, ?_⟩
    · intro a a' h
      exact Cofan.inj_injective_of_isColimit hE i h.1
    · intro x y hxy
      obtain ⟨j, a, (ha : e j a = x)⟩ := Cofan.inj_jointly_surjective_of_isColimit hE x
      have h : b j (p j a) = b i y := (w' j a).symm.trans ((congrArg q ha).trans hxy)
      obtain rfl : j = i := Cofan.eq_of_inj_apply_eq_of_isColimit hB _ _ h
      exact ⟨a, ha, hinj j h⟩
  · intro h
    apply (Cofan.isColimit_cofanTypes_iff _).1
    apply CofanTypes.isColimit_mk
    · intro x
      obtain ⟨i, y, (hy : b i y = q x)⟩ :=
        Cofan.inj_jointly_surjective_of_isColimit hB (q x)
      obtain ⟨a, ha, _⟩ := Types.exists_of_isPullback (h i) x y hy.symm
      exact ⟨i, a, ha⟩
    · intro i a a' (ha : e i a = e i a')
      exact Types.ext_of_isPullback (h i) ha
        (hinj i ((w' i a).symm.trans ((congrArg q ha).trans (w' i a'))))
    · intro i j a a' (ha : e i a = e j a')
      exact Cofan.eq_of_inj_apply_eq_of_isColimit hB _ _
        ((w' i a).symm.trans ((congrArg q ha).trans (w' j a')))

private theorem isColimit_cofan_iff_isPullback {I : Type u}
    {E B : I → SSet.{u}} {X Y : SSet.{u}} (p : ∀ i, E i ⟶ B i)
    (e : ∀ i, E i ⟶ X) (b : ∀ i, B i ⟶ Y) (q : X ⟶ Y)
    (w : ∀ i, e i ≫ q = p i ≫ b i) (hB : IsColimit (Cofan.mk Y b)) :
    Nonempty (IsColimit (Cofan.mk X e)) ↔ ∀ i, IsPullback (e i) (p i) q (b i) := by
  have h (d : SimplexCategoryᵒᵖ) :=
    types_isColimit_cofan_iff_isPullback (fun i ↦ (p i).app d) (fun i ↦ (e i).app d)
      (fun i ↦ (b i).app d) (q.app d) (fun i ↦ congr_app (w i) d)
      (isColimitCofanMkObjOfIsColimit ((evaluation _ (Type u)).obj d) B b hB)
  constructor
  · rintro ⟨hE⟩ i
    apply IsPullback.of_forall_isPullback_app
    intro d
    exact (h d).1 ⟨isColimitCofanMkObjOfIsColimit ((evaluation _ (Type u)).obj d) E e hE⟩ i
  · intro hpb
    refine ⟨evaluationJointlyReflectsColimits _ fun d ↦ ?_⟩
    exact (isColimitMapCoconeCofanMkEquiv ((evaluation _ (Type u)).obj d) E e).symm
      (((h d).2 fun i ↦ (hpb i).app d).some)

public section

namespace LeanFormalizations.Quasicategories

variable {I : Type u} {E B : I → SSet.{u}}

/-- Each component map is the pullback of the coproduct map along its base inclusion. -/
theorem isPullback_sigmaMap_ι (p : ∀ i, E i ⟶ B i) (i : I) :
    IsPullback (Limits.Sigma.ι E i) (p i) (Limits.Sigma.map p) (Limits.Sigma.ι B i) :=
  (isColimit_cofan_iff_isPullback p (Limits.Sigma.ι E) (Limits.Sigma.ι B) (Limits.Sigma.map p)
    (fun i ↦ Limits.Sigma.ι_map p i) (coproductIsCoproduct B)).1 ⟨coproductIsCoproduct E⟩ i

/-- The coproduct of a small family of left fibrations is a left fibration. -/
theorem leftFibrations_sigmaMap (p : ∀ i, E i ⟶ B i) (hp : ∀ i, leftFibrations (p i)) :
    leftFibrations (Limits.Sigma.map p) := by
  rintro _ _ _ @⟨n, a, ha⟩
  refine ⟨fun {x y} sq ↦ ?_⟩
  let ev := (evaluation _ (Type u)).obj (Opposite.op (SimplexCategory.mk (n + 1)))
  have hc := isColimitCofanMkObjOfIsColimit ev B (Limits.Sigma.ι B) (coproductIsCoproduct B)
  obtain ⟨i, b, hb⟩ := Cofan.inj_jointly_surjective_of_isColimit hc (SSet.yonedaEquiv y)
  let yi := SSet.yonedaEquiv.symm b
  have hy : yi ≫ Limits.Sigma.ι B i = y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hb
  let pb := isPullback_sigmaMap_ι p i
  let xi := pb.lift x ((Λ[n + 1, a]).ι ≫ yi) (by rw [Category.assoc, hy, sq.w])
  have sqi : CommSq xi (Λ[n + 1, a]).ι (p i) yi := ⟨pb.lift_snd _ _ _⟩
  have := hp i _ (leftHornInclusions.intro a ha)
  refine CommSq.HasLift.mk' ⟨sqi.lift ≫ Limits.Sigma.ι E i, ?_, ?_⟩
  · rw [← Category.assoc, sqi.fac_left, pb.lift_fst]
  · rw [Category.assoc, Limits.Sigma.ι_map, ← Category.assoc, sqi.fac_right, hy]

/-- Strict left-fibration extension along each summand gives strict extension along
the coproduct map, with the original fibration as its pullback. -/
theorem exists_leftFibration_extension_sigmaMap {A : I → SSet.{u}} (f : ∀ i, A i ⟶ B i)
    (extend : ∀ (i : I) ⦃V : SSet.{u}⦄ (r : V ⟶ A i), leftFibrations r →
      ∃ (W : SSet.{u}) (s : W ⟶ B i) (t : V ⟶ W), leftFibrations s ∧ IsPullback t r s (f i))
    {X : SSet.{u}} (p : X ⟶ ∐ A) (hp : leftFibrations p) :
    ∃ (Y : SSet.{u}) (q : Y ⟶ ∐ B) (e : X ⟶ Y),
      leftFibrations q ∧ IsPullback e p q (Limits.Sigma.map f) := by
  let V (i : I) := pullback p (Limits.Sigma.ι A i)
  let a (i : I) : V i ⟶ X := pullback.fst _ _
  let r (i : I) : V i ⟶ A i := pullback.snd _ _
  have hinput (i : I) : IsPullback (a i) (r i) p (Limits.Sigma.ι A i) :=
    IsPullback.of_hasPullback p (Limits.Sigma.ι A i)
  have hX := ((isColimit_cofan_iff_isPullback r a (Limits.Sigma.ι A) p
    (fun i ↦ (hinput i).w) (coproductIsCoproduct A)).2 hinput).some
  choose W s t hs ht using fun i ↦ extend i (r i) (leftFibrations.of_isPullback (hinput i) hp)
  let q := Limits.Sigma.map s
  let pb := IsPullback.of_hasPullback q (Limits.Sigma.map f)
  have houter (i : I) : IsPullback (t i ≫ Limits.Sigma.ι W i) (r i) q (Limits.Sigma.ι A i ≫ Limits.Sigma.map f) := by
    rw [Limits.Sigma.ι_map]
    exact (ht i).paste_horiz (isPullback_sigmaMap_ι s i)
  let cmp (i : I) := pb.lift (t i ≫ Limits.Sigma.ι W i) (r i ≫ Limits.Sigma.ι A i)
    (by rw [(houter i).w, Category.assoc])
  have hcmp (i : I) : IsPullback (cmp i) (r i) (pullback.snd q (Limits.Sigma.map f)) (Limits.Sigma.ι A i) :=
    (houter i).of_right' pb
  have hP := ((isColimit_cofan_iff_isPullback r cmp (Limits.Sigma.ι A) (pullback.snd q (Limits.Sigma.map f))
    (fun i ↦ (hcmp i).w) (coproductIsCoproduct A)).2 hcmp).some
  let iso := hX.coconePointUniqueUpToIso hP
  have hsnd : iso.hom ≫ pullback.snd q (Limits.Sigma.map f) = p := by
    apply hX.hom_ext
    rintro ⟨i⟩
    have h : a i ≫ iso.hom = cmp i := hX.comp_coconePointUniqueUpToIso_hom hP ⟨i⟩
    change a i ≫ iso.hom ≫ pullback.snd q (Limits.Sigma.map f) = a i ≫ p
    rw [← Category.assoc, h]
    exact (hcmp i).w.trans (hinput i).w.symm
  refine ⟨∐ W, q, iso.hom ≫ pullback.fst _ _, leftFibrations_sigmaMap s hs,
    IsPullback.of_iso_pullback ⟨?_⟩ iso rfl hsnd⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hsnd]

end LeanFormalizations.Quasicategories
