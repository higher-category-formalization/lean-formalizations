module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Limits.Types.Filtered

import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Filtered colimits of cartesian diagrams of left fibrations

The colimit step in Hebestreit–Heuts–Ruit, *A short proof of the straightening theorem*,
Proposition 5.8. In a filtered diagram of simplicial maps with pullback transition squares,
each stage is a pullback of the colimit map. If the stage maps are left fibrations, a left
horn lifts at a stage representing its bottom simplex, then maps to the colimit.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe v w u

variable {J : Type w} [Category.{v} J] [IsFiltered J]

private theorem types_isPullback_cocone_of_isPullback {E B : J ⥤ Type u} (π : E ⟶ B)
    (hcart : ∀ ⦃i j : J⦄ (f : i ⟶ j), IsPullback (E.map f) (π.app i) (π.app j) (B.map f))
    {cE : Cocone E} (hE : IsColimit cE) {cB : Cocone B} (hB : IsColimit cB)
    (q : cE.pt ⟶ cB.pt) (hq : ∀ i, cE.ι.app i ≫ q = π.app i ≫ cB.ι.app i) (i : J) :
    IsPullback (cE.ι.app i) (π.app i) q (cB.ι.app i) := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨hq i, ?_, ?_⟩
  · rintro x y ⟨hxy, hπ⟩
    obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hE x y).1 hxy
    exact Types.ext_of_isPullback (hcart f) hf hπ
  · intro x b hx
    obtain ⟨j, e, rfl⟩ := Types.jointly_surjective_of_isColimit hE x
    have hqb : cB.ι.app j (π.app j e) = cB.ι.app i b :=
      (ConcreteCategory.congr_hom (hq j) e).symm.trans hx
    obtain ⟨k, f, g, he⟩ := (Types.FilteredColimit.isColimit_eq_iff B hB).1 hqb
    have hπ : π.app k (E.map f e) = B.map g b :=
      (ConcreteCategory.congr_hom (π.naturality f) e).trans he
    obtain ⟨a, ha, hab⟩ := Types.exists_of_isPullback (hcart g) (E.map f e) b hπ
    refine ⟨a, ?_, hab⟩
    calc
      cE.ι.app i a = cE.ι.app k (E.map g a) :=
        (ConcreteCategory.congr_hom (cE.w g) a).symm
      _ = cE.ι.app k (E.map f e) := congrArg (cE.ι.app k) ha
      _ = cE.ι.app j e := ConcreteCategory.congr_hom (cE.w f) e

public section

namespace LeanFormalizations.Quasicategories

variable {E B : J ⥤ SSet.{u}} (π : E ⟶ B)
  (hcart : ∀ ⦃i j : J⦄ (f : i ⟶ j), IsPullback (E.map f) (π.app i) (π.app j) (B.map f))
  {cE : Cocone E} (hE : IsColimit cE) {cB : Cocone B} (hB : IsColimit cB)
  (q : cE.pt ⟶ cB.pt) (hq : ∀ i, cE.ι.app i ≫ q = π.app i ≫ cB.ι.app i)

include hcart hE hB hq in
/-- A stage of a cartesian filtered diagram is the pullback of its actual colimit map. -/
theorem isPullback_cocone_of_cartesian (i : J) :
    IsPullback (cE.ι.app i) (π.app i) q (cB.ι.app i) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  -- Evaluation is a left adjoint, so it preserves the supplied colimits.
  let ev := (evaluation _ (Type u)).obj d
  exact types_isPullback_cocone_of_isPullback (Functor.whiskerRight π ev)
    (fun {_ _} f ↦ (hcart f).app d) (isColimitOfPreserves ev hE) (isColimitOfPreserves ev hB)
    (q.app d) (fun j ↦ congr_app (hq j) d) i

include hcart hE hB hq in
/-- A cartesian filtered diagram of left fibrations has a left-fibration colimit map. -/
theorem leftFibrations_of_cartesian_colimit (hf : ∀ i, leftFibrations (π.app i)) :
    leftFibrations q := by
  rintro _ _ _ @⟨n, a, ha⟩
  refine ⟨fun {x y} sq ↦ ?_⟩
  let ev := (evaluation _ (Type u)).obj (Opposite.op (SimplexCategory.mk (n + 1)))
  obtain ⟨i, b, hb⟩ :=
    Types.jointly_surjective_of_isColimit (isColimitOfPreserves ev hB) (SSet.yonedaEquiv y)
  let yi := SSet.yonedaEquiv.symm b
  have hy : yi ≫ cB.ι.app i = y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hb
  let pb := isPullback_cocone_of_cartesian π hcart hE hB q hq i
  let xi := pb.lift x ((Λ[n + 1, a]).ι ≫ yi) (by rw [Category.assoc, hy, sq.w])
  have sqi : CommSq xi (Λ[n + 1, a]).ι (π.app i) yi := ⟨pb.lift_snd _ _ _⟩
  have := hf i _ (leftHornInclusions.intro a ha)
  refine CommSq.HasLift.mk' ⟨sqi.lift ≫ cE.ι.app i, ?_, ?_⟩
  · rw [← Category.assoc, sqi.fac_left, pb.lift_fst]
  · rw [Category.assoc, hq, ← Category.assoc, sqi.fac_right, hy]

end LeanFormalizations.Quasicategories
