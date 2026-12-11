module

public import LeanFormalizations.Quasicategories.CocartesianFibrations

/-!
# Base change of cocartesian fibrations

A marked horn lift over the original base pulls back with its prescribed base
simplex. Applied to outgoing lifts over edges, this gives stability of
cocartesian fibrations.

[HTT Proposition 2.4.1.3 (2)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L37-L50)
[HTT Proposition 2.4.2.3 (2)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L325-L333)
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial
open SSet

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- A cocartesian edge remains cocartesian after taking its pullback over a new base. -/
theorem isCocartesianEdge_of_isPullback {X X' Y Y' : SSet.{u}}
    {a : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {b : Y' ⟶ Y}
    (pull : IsPullback a p' p b) (e : (Δ[1] : SSet.{u}) ⟶ X')
    (he : IsCocartesianEdge p (e ≫ a)) : IsCocartesianEdge p' e := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p' e).2
  intro n d c sq hedge
  let over : CommSq (d ≫ a) (horn (0 + n + 2) 0).ι p (c ≫ b) := ⟨by
    rw [Category.assoc, pull.w, ← Category.assoc d, sq.w, Category.assoc]⟩
  have heOver : firstOuterHornInitialEdge n ≫ d ≫ a = e ≫ a := by
    rw [← Category.assoc, hedge]
  obtain ⟨f⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn p (e ≫ a)).1 he
    n over heOver).exists_lift
  refine CommSq.HasLift.mk' ⟨pull.lift f.l c f.fac_right, ?_, pull.lift_snd _ _ _⟩
  apply pull.hom_ext
  · rw [Category.assoc, pull.lift_fst]
    exact f.fac_left
  · rw [Category.assoc, pull.lift_snd]
    exact sq.w.symm

/-- Cocartesian fibrations are stable under arbitrary simplicial base change. -/
theorem cocartesianFibrations_of_isPullback {X X' Y Y' : SSet.{u}}
    {a : X' ⟶ X} {p' : X' ⟶ Y'} {p : X ⟶ Y} {b : Y' ⟶ Y}
    (pull : IsPullback a p' p b) (hp : cocartesianFibrations p) :
    cocartesianFibrations p' := by
  refine ⟨innerFibrations.of_isPullback pull hp.1, ?_⟩
  intro x g hx
  have h : (x ≫ a) ≫ p = stdSimplex.δ (1 : Fin 2) ≫ (g ≫ b) := by
    rw [Category.assoc, pull.w, ← Category.assoc x, hx, Category.assoc]
  obtain ⟨f, hSource, hBase, hf⟩ := hp.2 (x ≫ a) (g ≫ b) h
  let e := pull.lift f g hBase
  have hFirst : e ≫ a = f := pull.lift_fst _ _ _
  have hSecond : e ≫ p' = g := pull.lift_snd _ _ _
  refine ⟨e, ?_, hSecond, isCocartesianEdge_of_isPullback pull e (hFirst ▸ hf)⟩
  apply pull.hom_ext
  · rw [Category.assoc, hFirst, hSource]
  · rw [Category.assoc, hSecond, hx]

instance : cocartesianFibrations.{u}.IsStableUnderBaseChange where
  of_isPullback := cocartesianFibrations_of_isPullback

end LeanFormalizations.Quasicategories
