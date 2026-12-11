module

public import LeanFormalizations.Quasicategories.CocartesianFibrations

/-!
# Composition of cocartesian fibrations

A marked horn lifts through the second cocartesian edge and then through the
first. This proves the composition law for cocartesian edges and for outgoing
lifts of cocartesian fibrations.

[HTT Proposition 2.4.1.3 (3)](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L37-L58)
[HTT Proposition 2.4.2.3](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L325-L333)
-/

open CategoryTheory MorphismProperty
open scoped Simplicial
open SSet

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- An edge cocartesian for the first map whose image is cocartesian for the
second map is cocartesian for their composite. -/
theorem isCocartesianEdge_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hP : IsCocartesianEdge p e) (hQ : IsCocartesianEdge q (e ≫ p)) :
    IsCocartesianEdge (p ≫ q) e := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn (p ≫ q) e).2
  intro n d c sq hedge
  let squareQ : CommSq (d ≫ p) (horn (0 + n + 2) 0).ι q c :=
    ⟨(Category.assoc d p q).trans sq.w⟩
  have hMarkQ : firstOuterHornInitialEdge n ≫ d ≫ p = e ≫ p := by
    rw [← Category.assoc, hedge]
  obtain ⟨fillQ⟩ :=
    ((isCocartesianEdge_iff_hasLift_firstOuterHorn q (e ≫ p)).1 hQ n squareQ hMarkQ).exists_lift
  let squareP : CommSq d (horn (0 + n + 2) 0).ι p fillQ.l := ⟨fillQ.fac_left.symm⟩
  obtain ⟨fillP⟩ :=
    ((isCocartesianEdge_iff_hasLift_firstOuterHorn p e).1 hP n squareP hedge).exists_lift
  refine CommSq.HasLift.mk' ⟨fillP.l, fillP.fac_left, ?_⟩
  rw [← Category.assoc, fillP.fac_right, fillQ.fac_right]

/-- Cocartesian fibrations are closed under composition. -/
theorem cocartesianFibrations_comp {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (hp : cocartesianFibrations p) (hq : cocartesianFibrations q) :
    cocartesianFibrations (p ≫ q) := by
  refine ⟨innerFibrations.comp_mem _ _ hp.1 hq.1, ?_⟩
  intro x g h
  obtain ⟨eQ, hSourceQ, hBaseQ, hEdgeQ⟩ := hq.2 (x ≫ p) g ((Category.assoc _ _ _).trans h)
  obtain ⟨eP, hSourceP, hBaseP, hEdgeP⟩ := hp.2 x eQ hSourceQ.symm
  refine ⟨eP, hSourceP, ?_, isCocartesianEdge_comp p q eP hEdgeP ?_⟩
  · rw [← Category.assoc, hBaseP, hBaseQ]
  · rw [hBaseP]
    exact hEdgeQ

/-- Every isomorphism of simplicial sets is a cocartesian fibration. -/
theorem cocartesianFibrations_of_isIso {X Y : SSet.{u}} (p : X ⟶ Y) [IsIso p] :
    cocartesianFibrations p :=
  cocartesianFibrations_of_leftFibrations p (rlp_of_isIso _ p)

instance : cocartesianFibrations.{u}.IsMultiplicative where
  id_mem X := cocartesianFibrations_of_isIso (𝟙 X)
  comp_mem := cocartesianFibrations_comp

end LeanFormalizations.Quasicategories
