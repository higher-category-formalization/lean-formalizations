module

import LeanFormalizations.CategoryTheory.CoproductSwitchPrior
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! Switching infinitely many genuinely non-surjective maps. No finite stage surjects onto
the target, but each target element comes from a specified pre-limit stage. A separate
square permutes the target presentation and uses a nonidentity inverse off the changed slot. -/

open CategoryTheory Limits LeanFormalizations.CoproductSwitch
namespace LeanFormalizations.CoproductSwitchTests
noncomputable section
set_option backward.isDefEq.respectTransparency false

private def sumCocone {I : Type} (F : Discrete I ⥤ Type) : Cocone F :=
  ⟨Σ i : I, F.obj ⟨i⟩, Discrete.natTrans fun i ↦ ↾fun x ↦ ⟨i.as,x⟩⟩

private def sumColimit {I : Type} (F : Discrete I ⥤ Type) : IsColimit (sumCocone F) where
  desc s := ↾fun p ↦ s.ι.app ⟨p.1⟩ p.2
  fac _ _ := rfl
  uniq _ _ h := ConcreteCategory.hom_ext _ _ fun ⟨i,x⟩ ↦ ConcreteCategory.congr_hom (h ⟨i⟩) x

namespace Infinite
private abbrev A : Discrete ℕ ⥤ Type := Discrete.functor fun _ ↦ Unit
private abbrev B : Discrete ℕ ⥤ Type := Discrete.functor fun i ↦ Fin (i + 2)
private def τ : A ⟶ B := Discrete.natTrans fun i ↦ ↾fun _ ↦ (0 : Fin (i.as + 2))
private abbrev c (k : WithTop ℕ) := sumCocone ((sweep τ).obj k)
private abbrev hc (k : WithTop ℕ) := sumColimit ((sweep τ).obj k)
private def m : (sumCocone A).pt ⟶ (sumCocone B).pt := ↾fun p ↦ ⟨p.1,(0 : Fin (p.1+2))⟩
private abbrev r := refinement τ c hc (sumColimit A) (sumColimit B) m (fun _ ↦ rfl)
private abbrev tgt (j : ℕ) := targetLeg τ c j

private theorem at_target (j : ℕ) (y : Fin (j + 2)) :
    r.incl.app (Order.succ (j : WithTop ℕ)) (tgt j y) = ⟨j,y⟩ :=
  ConcreteCategory.congr_hom (targetLeg_incl τ c hc (sumColimit A) (sumColimit B) m (fun _ ↦ rfl) j) y

-- The last cut is a genuine limit, and a prescribed target point occurs at a specific earlier cut.
example (y : (sumCocone B).pt) : ∃ (a : Set.Iio (⊤ : WithTop ℕ)) (x : r.F.obj a.val), r.incl.app a x = y := by
  obtain ⟨j,y⟩ := y
  exact ⟨⟨_, WithTop.isSuccLimit_top.succ_lt (WithTop.coe_lt_top j)⟩, tgt j y, at_target j y⟩

-- Force the limit universal property against a cocone not supplied as a map out of the endpoint.
example (s : Cocone ((Set.principalSegIio (⊤ : WithTop ℕ)).monotone.functor ⋙ r.F)) :
    ∃! d : r.F.obj ⊤ ⟶ s.pt, ∀ a : Set.Iio (⊤ : WithTop ℕ),
      r.F.map (homOfLE a.property.le) ≫ d = s.ι.app a := by
  let _ := r.isWellOrderContinuous
  exact (r.F.isColimitOfIsWellOrderContinuous ⊤ WithTop.isSuccLimit_top).existsUnique s

-- At the finite cut k the point 1 in summand k is not in the image. Thus looking only at
-- finite stages cannot identify the colimit by a single surjective stage.
example (k : ℕ) : ¬ ∃ z : r.F.obj (k : WithTop ℕ), r.incl.app _ z = ⟨k,(1 : Fin (k+2))⟩ := by
  rintro ⟨⟨j,x⟩,e⟩
  have h := ConcreteCategory.congr_hom
    (stage_leg τ c hc (sumColimit A) (sumColimit B) m (fun _ ↦ rfl) (k : WithTop ℕ) ⟨j⟩) x
  have eq : (⟨j,exitMap (τ.app ⟨j⟩) (j : WithTop ℕ) k x⟩ : (sumCocone B).pt) = ⟨k,(1 : Fin (k+2))⟩ := h.symm.trans e
  obtain rfl : j = k := congrArg Sigma.fst eq
  let f := τ.app ⟨j⟩
  obtain ⟨z,hz⟩ := ((isIso_iff_bijective _).1 (enter_iso f (j : WithTop ℕ) (lt_irrefl _))).surjective x
  have v := ConcreteCategory.congr_hom (enter_exit f (j : WithTop ℕ) j) z
  change exitMap f (j : WithTop ℕ) j (enter f (j : WithTop ℕ) j z) = (0 : Fin (j+2)) at v
  rw [hz] at v
  have one : exitMap f (j : WithTop ℕ) j x = (1 : Fin (j+2)) := eq_of_heq (Sigma.mk.inj eq).2
  exact Fin.zero_ne_one (v.symm.trans one)
end Infinite

namespace Permuted
private abbrev F : Discrete Bool ⥤ Type := Discrete.functor fun _ ↦ Bool
private def τ : F ⟶ F := Discrete.natTrans fun i ↦ ↾fun x ↦ if i.as then false else !x
private def c : Cocone F := ⟨Bool × Bool,Discrete.natTrans fun i ↦ ↾fun x ↦ (i.as,x)⟩
private def d : Cocone F := ⟨Bool × Bool,Discrete.natTrans fun i ↦ ↾fun x ↦ (x,i.as)⟩
private def hc : IsColimit c where
  desc s := ↾fun p ↦ s.ι.app ⟨p.1⟩ p.2
  fac _ _ := rfl
  uniq _ _ h := ConcreteCategory.hom_ext _ _ fun p ↦ ConcreteCategory.congr_hom (h ⟨p.1⟩) p.2
private def hd : IsColimit d where
  desc s := ↾fun p ↦ s.ι.app ⟨p.2⟩ p.1
  fac _ _ := rfl
  uniq _ _ h := ConcreteCategory.hom_ext _ _ fun p ↦ ConcreteCategory.congr_hom (h ⟨p.2⟩) p.1
private def changeMap : c.pt ⟶ d.pt := ↾fun p ↦ (if p.1 then false else !p.2,p.1)
private theorem sq : IsPushout (τ.app ⟨true⟩) (c.ι.app ⟨true⟩) (d.ι.app ⟨true⟩) changeMap := by
  apply singlePushout τ _ _ hc hd changeMap (fun _ ↦ rfl)
  rintro ⟨k⟩ h; cases k
  · exact (isIso_iff_bijective _).2 (show Function.Bijective Bool.not from ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all, fun b ↦ ⟨!b, Bool.not_not b⟩⟩)
  · exact (h rfl).elim
private def readOld : c.pt ⟶ Bool := ↾fun p ↦ if p.1 then false else p.2
private def readNew : d.pt ⟶ Bool := sq.desc (𝟙 Bool) readOld rfl
example : readNew (true,false) = false ∧ readNew (true,true) = true :=
  ⟨congrArg (fun g : c.pt ⟶ Bool ↦ g (false,false)) (sq.inr_desc (𝟙 Bool) readOld rfl),
    congrArg (fun g : Bool ⟶ Bool ↦ g true) (sq.inl_desc (𝟙 Bool) readOld rfl)⟩
end Permuted

-- If both slots change, filling only the distinguished slot does not determine a map
-- on the other new point. This is not a pushout square for the indicated single slot.
private abbrev E : Discrete Bool ⥤ Type := Discrete.functor fun _ ↦ Empty
private abbrev U : Discrete Bool ⥤ Type := Discrete.functor fun _ ↦ Unit
private def add : E ⟶ U := Discrete.natTrans fun _ ↦ ↾Empty.elim
private def addBoth : (sumCocone E).pt ⟶ (sumCocone U).pt := ↾fun p ↦ p.2.elim
example : ¬ IsPushout (add.app ⟨false⟩) ((sumCocone E).ι.app ⟨false⟩)
    ((sumCocone U).ι.app ⟨false⟩) addBoth := by
  intro h
  let constant : (sumCocone U).pt ⟶ Bool := ↾fun _ ↦ false
  let tag : (sumCocone U).pt ⟶ Bool := ↾fun z ↦ z.1
  have eq : constant = tag := h.hom_ext rfl
    (ConcreteCategory.hom_ext _ _ fun z ↦ (show Empty from z.2).elim)
  exact Bool.false_ne_true (congrArg (fun k : (sumCocone U).pt ⟶ Bool ↦ k ⟨true,()⟩) eq)

-- Independently selected empty coproducts; this is an arrow between different types.
-- Neither a nonempty indexing type nor a separate hypothesis about identities is needed.
example (W : MorphismProperty (Type 0)) [W.IsStableUnderCobaseChange]
    [MorphismProperty.IsStableUnderTransfiniteComposition.{0} W] : W (↾Empty.elim : Empty ⟶ PEmpty) := by
  let A := Discrete.functor fun _ : Empty ↦ Unit
  let x : Cocone A := ⟨Empty,Discrete.natTrans fun i ↦ i.as.elim⟩
  let y : Cocone A := ⟨PEmpty,Discrete.natTrans fun i ↦ i.as.elim⟩
  have hx : IsColimit x := {
    desc := fun _ ↦ ↾Empty.elim
    fac := fun _ i ↦ i.as.elim
    uniq := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ a.elim }
  have hy : IsColimit y := {
    desc := fun _ ↦ ↾PEmpty.elim
    fac := fun _ i ↦ i.as.elim
    uniq := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun a ↦ a.elim }
  exact (stableOfShape W Empty).condition A A x y hx hy (𝟙 A) (fun i ↦ i.as.elim) _ (fun i ↦ i.as.elim)

end
end LeanFormalizations.CoproductSwitchTests
