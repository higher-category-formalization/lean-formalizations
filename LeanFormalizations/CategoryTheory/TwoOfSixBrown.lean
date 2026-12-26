/-
Copyright (c) 2026 Keima Akasaka (YonohaDomi). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# The two-out-of-six property from Brown factorization

Riehl--Verity, Elements of Infinity-Category Theory, Proposition C.1.8.
Only pullbacks of trivial fibrations are required, and the supplied
factorization property is used only on a weak equivalence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace LeanFormalizations.TwoOfSixBrown

universe v u

variable {M : Type u} [Category.{v} M]

/-- The existence of the pullbacks specified in the second assumption. -/
def HasTrivialPullbacks (W F : MorphismProperty M) : Prop :=
  ∀ {X Y S : M} (p : X ⟶ S) (h : Y ⟶ S), (F ⊓ W) p → HasPullback p h

/-- The factorization in the third assumption: the first map is a
section of a trivial fibration, and the second map is a trivial fibration. -/
def HasSectionTrivialFactorizations (W F : MorphismProperty M) : Prop :=
  ∀ {X Y : M} (a : X ⟶ Y), W a →
    ∃ (Z : M) (j : X ⟶ Z) (r : Z ⟶ X) (p : Z ⟶ Y),
      j ≫ r = 𝟙 X ∧ (F ⊓ W) r ∧ (F ⊓ W) p ∧ j ≫ p = a

/-- The exact retract step in Proposition C.1.8. A map is a retract of
the composite with a map admitting a retraction. The arrow category
records both actual commutative squares. -/
def compositionRetract {A B C' : M} (f : A ⟶ B) (t : B ⟶ C')
    (s : C' ⟶ B) (hs : t ≫ s = 𝟙 B) : RetractArrow f (f ≫ t) where
  i := Arrow.homMk' (𝟙 A) t (Category.id_comp _)
  r := Arrow.homMk' (𝟙 A) s (by
    rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  retract := by
    apply Arrow.hom_ext
    · change 𝟙 A ≫ 𝟙 A = 𝟙 A
      exact Category.id_comp _
    · change t ≫ s = 𝟙 B
      exact hs

/-- Proposition C.1.8, with the original classes of maps and all three
original assumptions. There is no assumption of all pullbacks, a model
structure, or closure of arbitrary fibrations under composition. -/
theorem twoOfSix (W F : MorphismProperty M)
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    [(F ⊓ W).IsStableUnderBaseChange]
    (hpull : HasTrivialPullbacks W F)
    (hfactor : HasSectionTrivialFactorizations W F)
    {A B C' D : M} (f : A ⟶ B) (g : B ⟶ C') (h : C' ⟶ D)
    (hfg : W (f ≫ g)) (hgh : W (g ≫ h)) :
    W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h) := by
  obtain ⟨D', j, r, p, hjr, _, hp, hjp⟩ := hfactor (g ≫ h) hgh
  let _ : HasPullback p h := hpull p h hp
  let t : B ⟶ pullback p h := pullback.lift j g hjp
  have ht₁ : t ≫ pullback.fst p h = j := pullback.lift_fst j g hjp
  have ht₂ : t ≫ pullback.snd p h = g := pullback.lift_snd j g hjp
  have hq : W (pullback.snd p h) := ((F ⊓ W).pullback_snd p h hp).2
  have hft : W (f ≫ t) :=
    W.of_postcomp (f ≫ t) (pullback.snd p h) hq
      (by simpa only [Category.assoc, ht₂] using hfg)
  have htr : t ≫ (pullback.fst p h ≫ r) = 𝟙 B := by
    rw [← Category.assoc, ht₁, hjr]
  have hf : W f :=
    W.of_retract (compositionRetract f t (pullback.fst p h ≫ r) htr) hft
  have hg : W g := W.of_precomp f g hf hfg
  have hh : W h := W.of_precomp g h hg hgh
  exact ⟨hf, hg, hh, W.comp_mem f (g ≫ h) hf hgh⟩

end LeanFormalizations.TwoOfSixBrown
