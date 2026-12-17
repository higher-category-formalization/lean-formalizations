module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Gluing left fibrations over a simplicial pushout

The pushout step in the proof of Proposition 5.8 of Hebestreit, Heuts, and Ruit,
[*A short proof of the straightening theorem*](https://arxiv.org/pdf/2111.00069#page=28),
glues two left fibrations with isomorphic restrictions over the attaching shape.
The simplicial pushout along a monomorphism is van Kampen, so the two restrictions
of the glued map are pullbacks. Every base simplex comes from one arm, where its
left horn lifts using that pullback and the given left fibration.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A map over a simplicial pushout is a left fibration if both of its pullback
restrictions to the two arms are left fibrations. -/
theorem leftFibrations_of_isPushout_of_isPullback
    {A B C D E F G : SSet.{u}} {a : A ⟶ C} {b : A ⟶ B} {c : C ⟶ D} {d : B ⟶ D}
    (hD : IsPushout a b c d) {p : E ⟶ C} {q : F ⟶ B} {r : G ⟶ D}
    {e : E ⟶ G} {f : F ⟶ G} (he : IsPullback e p r c) (hf : IsPullback f q r d)
    (hp : leftFibrations p) (hq : leftFibrations q) : leftFibrations r := by
  intro K L j hj
  rcases hj with @⟨n, i, hi⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  have liftThrough {T H : SSet.{u}} {t : T ⟶ D} {s : H ⟶ T} {j : H ⟶ G}
      (hpb : IsPullback j s r t) (hs : leftFibrations s)
      {v' : (Δ[n + 1] : SSet.{u}) ⟶ T} (hv : v' ≫ t = v) : sq.HasLift := by
    have comm : u ≫ r = (Λ[n + 1, i].ι ≫ v') ≫ t := by
      rw [Category.assoc, hv, sq.w]
    have sq' : CommSq (hpb.lift u (Λ[n + 1, i].ι ≫ v') comm) Λ[n + 1, i].ι s v' :=
      ⟨hpb.lift_snd _ _ _⟩
    let := hs _ (.intro i hi)
    exact CommSq.HasLift.mk' ⟨sq'.lift ≫ j, by
      rw [← Category.assoc, sq'.fac_left, IsPullback.lift_fst], by
      rw [Category.assoc, hpb.w, ← Category.assoc, sq'.fac_right, hv]⟩
  have hd := hD.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋n + 1⦌))
  rcases Types.eq_or_eq_of_isPushout hd (SSet.yonedaEquiv v) with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact liftThrough he hp (v' := SSet.yonedaEquiv.symm x)
      (SSet.yonedaEquiv.injective (by rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]))
  · exact liftThrough hf hq (v' := SSet.yonedaEquiv.symm x)
      (SSet.yonedaEquiv.injective (by rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]))

/-- Glue two left fibrations over one actual simplicial pushout along a monomorphism.
The isomorphism of restrictions commutes with the projections to the attaching shape.
The returned map has both prescribed cartesian restrictions. -/
theorem leftFibrations_glue_pushout
    {A B C D E F : SSet.{u}} {a : A ⟶ C} {b : A ⟶ B} [Mono b]
    {c : C ⟶ D} {d : B ⟶ D} (hD : IsPushout a b c d)
    {p : E ⟶ C} {q : F ⟶ B} (hp : leftFibrations p) (hq : leftFibrations q)
    (e : pullback p a ≅ pullback q b)
    (he : e.hom ≫ pullback.snd q b = pullback.snd p a) :
    ∃ r : pushout (pullback.fst p a) (e.hom ≫ pullback.fst q b) ⟶ D,
      leftFibrations r ∧ IsPullback (pushout.inl _ _) p r c ∧
        IsPullback (pushout.inr _ _) q r d := by
  let u := pullback.fst p a
  let v := e.hom ≫ pullback.fst q b
  have ha : IsPullback u (pullback.snd p a) p a := IsPullback.of_hasPullback _ _
  have hb : IsPullback v (pullback.snd p a) q b := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl he
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have hw : u ≫ p ≫ c = v ≫ q ≫ d := by
    rw [← Category.assoc, ha.w, Category.assoc, hD.w, ← Category.assoc, ← hb.w, Category.assoc]
  let r := pushout.desc (p ≫ c) (q ≫ d) hw
  have hTop := IsPushout.of_hasPushout u v
  have hc : CommSq (pushout.inl u v) p r c := ⟨pushout.inl_desc _ _ _⟩
  have hd : CommSq (pushout.inr u v) q r d := ⟨pushout.inr_desc _ _ _⟩
  have hSides := (Adhesive.van_kampen' hD u v (pushout.inl u v) (pushout.inr u v)
    (pullback.snd p a) p q r ha hb hc hd hTop.toCommSq).1 hTop
  exact ⟨r, leftFibrations_of_isPushout_of_isPullback hD hSides.1 hSides.2 hp hq, hSides⟩

end LeanFormalizations.Quasicategories
