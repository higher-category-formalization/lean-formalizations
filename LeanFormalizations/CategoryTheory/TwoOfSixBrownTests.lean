/-
Copyright (c) 2026 Keima Akasaka (YonohaDomi). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanFormalizations.CategoryTheory.TwoOfSixBrown
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

open CategoryTheory CategoryTheory.Limits

namespace LeanFormalizations.TwoOfSixBrownTests

open LeanFormalizations.TwoOfSixBrown

universe v u

section Generic

variable {M : Type u} [Category.{v} M] (W F : MorphismProperty M)
  [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
  [(F ⊓ W).IsStableUnderBaseChange]
  (hpull : HasTrivialPullbacks W F)
  (hfactor : HasSectionTrivialFactorizations W F)
  {A B C' D : M} (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D)
  (hfg : W (f ≫ g)) (hgh : W (g ≫ h))

example : W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h) :=
  twoOfSix W F hpull hfactor f g h hfg hgh

example (t : B ⟶ C') (s : C' ⟶ B) (hs : t ≫ s = 𝟙 B) :
    (compositionRetract f t s hs).i.left = 𝟙 A ∧
      (compositionRetract f t s hs).i.right = t ∧
      (compositionRetract f t s hs).r.left = 𝟙 A ∧
      (compositionRetract f t s hs).r.right = s :=
  ⟨rfl, rfl, rfl, rfl⟩

example (t : B ⟶ C') (s : C' ⟶ B) (hs : t ≫ s = 𝟙 B) :
    (compositionRetract f t s hs).i ≫ (compositionRetract f t s hs).r = 𝟙 _ :=
  (compositionRetract f t s hs).retract

end Generic

section Types

noncomputable section

private abbrev W : MorphismProperty (Type) := MorphismProperty.isomorphisms _
private abbrev F : MorphismProperty (Type) := ⊤

private theorem typePullbacks : HasTrivialPullbacks W F := by
  intro X Y S p h hp
  infer_instance

private theorem typeFactorizations : HasSectionTrivialFactorizations W F := by
  intro X Y f hf
  refine ⟨X, 𝟙 X, 𝟙 X, f, Category.id_comp _, ⟨trivial, ?_⟩,
    ⟨trivial, hf⟩, Category.id_comp _⟩
  change IsIso (𝟙 X)
  infer_instance

/-- A genuinely moving isomorphism, swapping the two elements of Bool. -/
private def swapEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private abbrev swap : (Bool : Type) ⟶ Bool := swapEquiv.toIso.hom

example : swap false = true := rfl

example : swap true = false := rfl

example : swap ≠ 𝟙 Bool := by
  intro e
  have hh : true = false := congrArg (fun k : (Bool : Type) ⟶ Bool => k false) e
  exact (by decide : true ≠ false) hh

/-- Test the original assumptions and the actual two composites in Type,
not just a derived class of labels. -/
example : W swap ∧ W swap ∧ W swap ∧ W (swap ≫ swap ≫ swap) :=
  twoOfSix W F typePullbacks typeFactorizations swap swap swap
    (by change IsIso (swap ≫ swap); infer_instance)
    (by change IsIso (swap ≫ swap); infer_instance)

private def collapse : (Bool : Type) ⟶ Bool := TypeCat.ofHom (fun _ => false)

example : W (swap ≫ swap) := by
  change IsIso (swap ≫ swap)
  infer_instance

/-- A missing original composite assumption genuinely matters: the other
composite can be the constant map, which identifies the two labels. -/
example : ¬ W (swap ≫ collapse) := by
  intro h
  have hi : Function.Injective (swap ≫ collapse) :=
    ((isIso_iff_bijective (swap ≫ collapse)).mp h).1
  have e : (swap ≫ collapse) false = (swap ≫ collapse) true := rfl
  exact (by decide : false ≠ true) (hi e)

end

end Types

end LeanFormalizations.TwoOfSixBrownTests
