module

import LeanFormalizations.Quasicategories.WalkingCellDiagonals
import LeanFormalizations.Quasicategories.EnrichedHomWordQuotientPushout
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory Limits EnrichedCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.WalkingCellDiagonalsTests

open RightMappingComparison SimplicialWalkingArrow WalkingCellDiagonals EnrichedHomWordBoundary
attribute [local instance] enrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev disc (T : Type) : SSet.{0} := (Functor.const _).obj T
private abbrev dm {X Y : Type} (f : X → Y) : disc X ⟶ disc Y := (Functor.const _).map (TypeCat.ofHom f)
private abbrev W := walkingSimplicialArrow.{0}
private abbrev i : disc Unit ⟶ disc Bool := dm fun _ ↦ false
private abbrev top : disc Unit ⟶ disc (Fin 3) := dm fun _ ↦ 0
private abbrev p : disc (Fin 3) ⟶ disc Bool := dm fun x ↦ decide (x = 2)
private abbrev bot : disc Bool ⟶ disc Bool := dm fun _ ↦ false
private abbrev point (k : Fin 3) : disc Bool ⟶ disc (Fin 3) := dm fun z ↦ if z then k else 0

private theorem baseSq : CommSq top i p bot := ⟨rfl⟩
private theorem sq : CommSq (W.map top) (W.map i) (W.map p) (W.map bot) := baseSq.map W
private theorem attach : IsPushout (W.map i) (𝟙 _) (𝟙 _) (W.map i) := IsPushout.of_id_snd

private def liftAt (k : Fin 3) (hk : k ≠ 2) : sq.LiftStruct where
  l := W.map (point k)
  fac_left := by
    rw [← W.map_comp]; apply congrArg W.map
    rfl
  fac_right := by
    rw [← W.map_comp]; apply congrArg W.map
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    cases x
    · rfl
    · exact decide_eq_false hk

private theorem readAt (k : Fin 3) (hk : k ≠ 2) :
    (attachmentEquiv attach sq (liftAt k hk)).l = point k := by
  rw [attachmentEquiv_apply attach sq (liftAt k hk)]
  change (point k) ≫ eqToHom _ = point k
  exact Category.comp_id _

-- Two actual diagonals have distinct hom coordinates. The third candidate has the
-- wrong target even though it has the required value at the old generator.
example : liftAt 0 (by decide) ≠ liftAt 1 (by decide) ∧
    ¬ ∃ d : sq.LiftStruct, (attachmentEquiv attach sq d).l = point 2 := by
  constructor
  · intro h
    have e := congrArg (fun d : sq.LiftStruct ↦ (attachmentEquiv attach sq d).l) h
    rw [readAt, readAt] at e
    exact (by decide : (0 : Fin 3) ≠ 1) (ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) true)
  · rintro ⟨d, hd⟩
    have e := (attachmentEquiv attach sq d).fac_right
    rw [hd] at e
    have hn := ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) true
    exact (by decide : true ≠ false) hn

-- The constant-one coordinate meets the target condition but changes the old value.
example : (dm (fun _ : Bool ↦ (1 : Fin 3))) ≫ p = bot ∧
    ¬ ∃ d : sq.LiftStruct, (attachmentEquiv attach sq d).l = dm (fun _ : Bool ↦ (1 : Fin 3)) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨d, hd⟩
  have e := (attachmentEquiv attach sq d).fac_left
  rw [hd] at e
  exact (by decide : (1 : Fin 3) ≠ 0) (ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) ())

-- Postcomposition with the noninjective arrow collapses the first two choices.
private theorem changeTarget : CommSq (W.map p) (W.map p) (𝟙 _) (𝟙 _) := ⟨rfl⟩

example : mapLift sq changeTarget (liftAt 0 (by decide)) =
    mapLift sq changeTarget (liftAt 1 (by decide)) := by
  apply (attachmentEquiv attach (sq.horiz_comp changeTarget)).injective
  apply CommSq.LiftStruct.ext
  rw [attachmentEquiv_mapLift attach sq changeTarget (liftAt 0 _),
    attachmentEquiv_mapLift attach sq changeTarget (liftAt 1 _), readAt, readAt]
  change point 0 ≫ p = point 1 ≫ p
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro z
  cases z <;> rfl

-- In the strict word-quotient pushout the attaching endpoints may both be x. The
-- reconstructed functor has its prescribed old value and its actual new-generator value.
universe u
variable {A C D : SCat.{u}} {T : SSet.{u}} {S : T.Subcomplex} {x : A}
    (k : (S : SSet.{u}) ⟶ (x ⟶[SSet] x))

private theorem loopAttach : IsPushout (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching k).val
    (enrichedWordQuotientGenerator k).val (oldEnrichedHomToWordQuotientCategory k) :=
  IsPushout.of_isColimit (enrichedWordQuotientAttachingCoconeIsColimit k)

example {t : A ⟶ C} {p : C ⟶ D} {s : enrichedWordQuotientCategory k ⟶ D}
    (q : CommSq t (oldEnrichedHomToWordQuotientCategory k) p s)
    (d : (homSquare (cellSquare (loopAttach k) q)).LiftStruct) :
    ∃ z : enrichedWordQuotientCategory k ⟶ C,
      oldEnrichedHomToWordQuotientCategory k ≫ z = t ∧ z ≫ p = s ∧
        (enrichedWordQuotientGenerator k).val ≫ z = ((markedFunctorEquiv T _ _).symm d.l).val :=
  ⟨_, glue_old (loopAttach k) q d, ((attachmentEquiv (loopAttach k) q).symm d).fac_right,
    glue_new (loopAttach k) q d⟩

end
end LeanFormalizations.Quasicategories.WalkingCellDiagonalsTests
