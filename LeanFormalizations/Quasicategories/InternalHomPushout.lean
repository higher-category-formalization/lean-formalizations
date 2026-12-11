module

public import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
public import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Internal homs out of simplicial pushouts

Maps out of a simplicial pushout into a fixed target form a pullback of
internal homs. Uncurrying turns the compatibility into the actual
pushout condition after tensoring by the test simplicial set. Restriction
along a monomorphism is an isofibration for a quasicategory target.
This is used in the comparison of joins in HTT Proposition 4.2.1.2.
See also Riehl–Verity, Proposition D.5.2(ii).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u

namespace LeanFormalizations.Quasicategories

/-- Precomposition into a fixed simplicial set turns the given pushout into a pullback. -/
theorem isPullback_pre_of_isPushout {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout f g i j) (Q : SSet.{u}) :
    IsPullback ((pre i).app Q) ((pre j).app Q) ((pre f).app Q) ((pre g).app Q) := by
  have condition : (pre i).app Q ≫ (pre f).app Q = (pre j).app Q ≫ (pre g).app Q := by
    change (pre i ≫ pre f).app Q = (pre j ≫ pre g).app Q
    rw [← pre_map, ← pre_map, h.w]
  let ht (T : SSet.{u}) : IsPushout (f ▷ T) (g ▷ T) (i ▷ T) (j ▷ T) :=
    (tensorRight T).map_isPushout h
  let lift (s : PullbackCone ((pre f).app Q) ((pre g).app Q)) : s.pt ⟶ (ihom D).obj Q :=
    curry ((ht s.pt).desc (uncurry s.fst) (uncurry s.snd) (by
      have hs := congrArg uncurry s.condition
      simpa only [uncurry_pre_app] using hs))
  have left (s : PullbackCone ((pre f).app Q) ((pre g).app Q)) :
      lift s ≫ (pre i).app Q = s.fst := by
    apply uncurry_injective
    rw [uncurry_pre_app]
    change (i ▷ s.pt) ≫ uncurry (curry ((ht s.pt).desc _ _ _)) = _
    rw [uncurry_curry, (ht s.pt).inl_desc]
  have right (s : PullbackCone ((pre f).app Q) ((pre g).app Q)) :
      lift s ≫ (pre j).app Q = s.snd := by
    apply uncurry_injective
    rw [uncurry_pre_app]
    change (j ▷ s.pt) ≫ uncurry (curry ((ht s.pt).desc _ _ _)) = _
    rw [uncurry_curry, (ht s.pt).inr_desc]
  refine IsPullback.of_isLimit' ⟨condition⟩
    (PullbackCone.IsLimit.mk condition lift left right (fun s m hm₁ hm₂ ↦ ?_))
  apply uncurry_injective
  apply (ht s.pt).hom_ext
  · rw [← uncurry_pre_app, ← uncurry_pre_app, hm₁, left]
  · rw [← uncurry_pre_app, ← uncurry_pre_app, hm₂, right]

/-- Precomposition along a simplicial monomorphism induces an isofibration into a quasicategory. -/
theorem quasicategoryIsofibrations_pre_of_mono {A B : SSet.{u}} (f : A ⟶ B) [Mono f]
    (Q : SSet.{u}) [Q.Quasicategory] :
    SSet.quasicategoryIsofibrations ((pre f).app Q) := by
  let : IsIso (terminal.from (⊤_ SSet.{u})) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  let : (⊤_ SSet.{u}).Quasicategory := (SSet.quasicategory_iff_innerFibration _).2
    ((SSet.innerFibration_iff _).2 (SSet.innerFibrations.of_isIso _))
  exact quasicategoryIsofibrations_leibnizCotensor (SSet.quasicategoryIsofibrations_terminal_from Q)
    (Functor.PullbackObjObj.ofIsTerminal internalHom f (terminal.from Q) terminalIsTerminal)

end LeanFormalizations.Quasicategories
