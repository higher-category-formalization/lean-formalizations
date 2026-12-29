module

import LeanFormalizations.CategoryTheory.InversionPushout
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-! A four-object left proper model category separates the two inversion tests at a
noncofibrational mark. A separate set pushout verifies both named comparison legs. -/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open LeanFormalizations.InversionPushout

namespace LeanFormalizations.InversionPushoutTests

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev L := Set Bool
private local instance : CategoryWithWeakEquivalences L := ⟨fun X Y _ ↦ (X = ⊤ ↔ Y = ⊤)⟩
private local instance : CategoryWithCofibrations L := ⟨fun X Y _ ↦ X = Y ∨ Y = ⊤⟩
private local instance : CategoryWithFibrations L := ⟨⊤⟩

-- A retract in a poset has the very same endpoints as the original arrow.
private theorem retracts (P : MorphismProperty L) : P.IsStableUnderRetracts where
  of_retract {X Y U V f g} r hg := by
    obtain rfl : X = U := le_antisymm r.i.left.le r.r.left.le
    obtain rfl : Y = V := le_antisymm r.i.right.le r.r.right.le
    exact (Subsingleton.elim g f) ▸ hg

local instance : ModelCategory L where
  categoryWithWeakEquivalences := inferInstance
  categoryWithCofibrations := inferInstance
  categoryWithFibrations := inferInstance
  cm2 := { comp_mem := fun _ _ hf hg ↦ Iff.trans hf hg
           of_precomp := fun _ _ hf hfg ↦ Iff.trans (Iff.symm hf) hfg
           of_postcomp := fun _ _ hg hfg ↦ Iff.trans hfg (Iff.symm hg) }
  cm3a := retracts _
  cm3b := retracts _
  cm3c := retracts _
  cm4a {A B X Y} i p hi hw _ := by
    obtain rfl : A = B := (show A = B ∨ B = ⊤ from hi.mem).elim id (fun h ↦ (Iff.mpr hw.mem h).trans h.symm)
    rw [Subsingleton.elim i (𝟙 A)]; infer_instance
  cm4b {A B X Y} i p hi _ hw := by
    obtain h | h := (show A = B ∨ B = ⊤ from hi.mem)
    · subst B; rw [Subsingleton.elim i (𝟙 A)]; infer_instance
    · refine ⟨fun {a b} _ ↦ ?_⟩
      have hy : Y = ⊤ := top_unique (h ▸ b.le)
      exact CommSq.HasLift.mk' ⟨homOfLE (show B ≤ X from (Iff.mpr hw.mem hy) ▸ le_top),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  cm5a := ⟨fun {A B} f ↦ ⟨{ Z := A, i := 𝟙 A, p := f, fac := Category.id_comp f,
                            hi := ⟨Or.inl rfl, Iff.rfl⟩, hp := trivial }⟩⟩
  cm5b := ⟨fun {A B} f ↦ by
    by_cases h : B = ⊤
    · exact ⟨{ Z := B, i := f, p := 𝟙 B, fac := Category.comp_id f,
               hi := Or.inr h, hp := ⟨trivial, Iff.rfl⟩ }⟩
    · have ha : A ≠ ⊤ := fun he ↦ h (top_unique (he ▸ f.le))
      exact ⟨{ Z := A, i := 𝟙 A, p := f, fac := Category.id_comp f,
               hi := Or.inl rfl, hp := ⟨trivial, iff_of_false ha h⟩ }⟩⟩

private local instance : (weakEquivalences L).IsStableUnderCobaseChangeAgainst (cofibrations L) where
  isStableUnderCobaseChangeAlong {A B} i hi := by
    refine ⟨fun {U V} {a m w} sq hw ↦ ?_⟩
    obtain h | h := (show A = B ∨ B = ⊤ from hi)
    · subst B
      have e : U = V := le_antisymm a.le (sq.desc w (𝟙 U) (Subsingleton.elim _ _)).le
      change A = ⊤ ↔ V = ⊤
      rw [← e]; exact hw
    · have hv : V = ⊤ := top_unique (h ▸ m.le)
      exact iff_of_true h hv

private abbrev point : L := ⊥
private abbrev red : L := {false}
private abbrev blue : L := {true}
private abbrev q : point ⟶ red := homOfLE bot_le
private abbrev f : point ⟶ blue := homOfLE bot_le

private theorem properRed : red ≠ ⊤ := fun h ↦ (by decide : true ∉ red) (h ▸ Set.mem_univ true)
private theorem properBlue : blue ≠ ⊤ := fun h ↦ (by decide : false ∉ blue) (h ▸ Set.mem_univ false)
private theorem properPoint : point ≠ ⊤ := fun h ↦ (show true ∉ point from Set.notMem_empty _) (h ▸ Set.mem_univ true)
private instance : WeakEquivalence q := ⟨iff_of_false properPoint properRed⟩
private theorem joinFull : blue ⊔ red = (⊤ : L) := by
  ext x; cases x <;> simp [blue, red]

-- Replacing q by its factorization id;q, its derived units are isomorphisms.
-- The strict construction passes the test on *all cofibrational marks*, yet the
-- omitted noncofibrational f has a non-weak-equivalence unit and comparison.
example : AllTest (𝟙 point) (fun _ ↦ True) ∧ CofTest q (fun _ ↦ True) ∧ ¬ Cofibration f ∧
    ¬ WeakEquivalence (pushout.inl f q) ∧ ¬ WeakEquivalence (intervalMap f (𝟙 point) q (Category.id_comp _)) := by
  have hd : AllTest (𝟙 point) (fun _ ↦ True) := fun _ _ ↦ inferInstance
  have hr : CofTest q (fun _ ↦ True) := (cof_iff_all (𝟙 point) q (Category.id_comp q) (fun _ ↦ True)
    (by intros; trivial)).2 hd
  have bad : ¬ WeakEquivalence (pushout.inl f q) := by
    intro hh; apply properBlue; apply Iff.mpr hh.mem
    rw [Limits.CompleteLattice.pushout_eq_sup, joinFull]
  refine ⟨hd, hr, fun h ↦ ?_, bad, fun hm ↦ bad ?_⟩
  · obtain h | h := (show point = blue ∨ blue = ⊤ from h.mem)
    · exact (show true ∉ point from Set.notMem_empty _) (h ▸ (by decide : true ∈ blue))
    · exact properBlue h
  · rw [← inl_intervalMap f (𝟙 point) q (Category.id_comp q)]; infer_instance

section Sets
-- An interval comparison collapses two genuine adjoined elements while preserving
-- both the old Bool leg and the prescribed attaching point.
private abbrev base : (Unit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ false
private abbrev entry : (Unit : Type) ⟶ Option Bool := TypeCat.ofHom fun _ ↦ none
private abbrev squash : (Option Bool : Type) ⟶ Bool := TypeCat.ofHom Option.isSome
private abbrev fresh (b : Bool) : (Unit : Type) ⟶ pushout base entry :=
  TypeCat.ofHom (fun _ : Unit ↦ some b) ≫ pushout.inr base entry
private def readBit : pushout base entry ⟶ Bool :=
  pushout.desc (𝟙 _) (TypeCat.ofHom (fun z : Option Bool ↦ z.getD false)) rfl
private abbrev compareBits := intervalMap base entry squash (rfl : entry ≫ squash = entry ≫ squash)

example : fresh false ≠ fresh true ∧ fresh false ≫ compareBits = fresh true ≫ compareBits ∧
    pushout.inl base entry ≫ compareBits = pushout.inl base (entry ≫ squash) := by
  refine ⟨?_, ?_, inl_intervalMap ..⟩
  · intro eq
    have h := congrArg (· ≫ readBit) eq
    simp only [fresh, readBit, Category.assoc, pushout.inr_desc] at h
    exact Bool.false_ne_true (ConcreteCategory.congr_hom h ())
  · simp only [fresh, compareBits, Category.assoc, inr_intervalMap]
    rw [← Category.assoc, ← Category.assoc]; rfl

-- Target change alone merges the old values but must not merge the two new ones.
private abbrev foldOld : (Bool : Type) ⟶ Unit := TypeCat.ofHom fun _ ↦ ()
private abbrev newTarget := targetMap base entry foldOld (rfl : base ≫ foldOld = base ≫ foldOld)
private def recoverBit : pushout (base ≫ foldOld) entry ⟶ Bool :=
  pushout.desc (TypeCat.ofHom (fun _ : Unit ↦ false)) (TypeCat.ofHom (fun z : Option Bool ↦ z.getD false)) rfl

example : (TypeCat.ofHom (fun _ : Unit ↦ false)) ≫ pushout.inl base entry ≫ newTarget =
      (TypeCat.ofHom (fun _ : Unit ↦ true)) ≫ pushout.inl base entry ≫ newTarget ∧
    fresh false ≫ newTarget ≠ fresh true ≫ newTarget := by
  constructor
  · rw [inl_targetMap, ← Category.assoc, ← Category.assoc]; rfl
  · intro eq
    have h := congrArg (· ≫ recoverBit) eq
    simp only [fresh, newTarget, recoverBit, Category.assoc, inr_targetMap_assoc, pushout.inr_desc] at h
    exact Bool.false_ne_true (ConcreteCategory.congr_hom h ())

end Sets

end
end LeanFormalizations.InversionPushoutTests
