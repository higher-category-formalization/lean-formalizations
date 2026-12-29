module

import LeanFormalizations.CategoryTheory.LocalizedBatchInversion
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! Concrete family in the set-valued trivial model (HTT A.2.1.2). One pair is
repeated and a second pair shares an endpoint. The localized image distinguishes
a map that respects only the first pair from a nonconstant map respecting both. -/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.InversionPushout LeanFormalizations.BatchInversion

namespace LeanFormalizations.LocalizedBatchInversionTests
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev Sets := Type
private local instance : CategoryWithWeakEquivalences Sets := ⟨isomorphisms Sets⟩
private local instance : CategoryWithCofibrations Sets := ⟨⊤⟩
private local instance : CategoryWithFibrations Sets := ⟨⊤⟩

private theorem trivial_cof : trivialCofibrations Sets = isomorphisms Sets := top_inf_eq _
private theorem trivial_fib : trivialFibrations Sets = isomorphisms Sets := top_inf_eq _

private local instance : ModelCategory Sets where
  categoryWithWeakEquivalences := inferInstance
  categoryWithCofibrations := inferInstance
  categoryWithFibrations := inferInstance
  cm2 := inferInstanceAs (isomorphisms Sets).HasTwoOutOfThreeProperty
  cm3a := inferInstanceAs (isomorphisms Sets).IsStableUnderRetracts
  cm3b := ⟨by intros; trivial⟩
  cm3c := ⟨by intros; trivial⟩
  cm4a i p _ hi _ := by have _ : IsIso i := hi.mem; infer_instance
  cm4b i p _ _ hp := by have _ : IsIso p := hp.mem; infer_instance
  cm5a := by
    rw [trivial_cof]; constructor; intro X Y f
    exact ⟨{ Z := X, i := 𝟙 X, p := f, hi := inferInstanceAs (IsIso (𝟙 X)), hp := trivial }⟩
  cm5b := by
    rw [trivial_fib]; constructor; intro X Y f
    exact ⟨{ Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := inferInstanceAs (IsIso (𝟙 Y)) }⟩

private local instance : (weakEquivalences Sets).IsStableUnderCobaseChangeAgainst (cofibrations Sets) := by
  change (isomorphisms Sets).IsStableUnderCobaseChangeAgainst ⊤
  infer_instance
private local instance : (𝟭 Sets).IsLocalization (weakEquivalences Sets) :=
  inferInstanceAs ((𝟭 Sets).IsLocalization (isomorphisms Sets))
private local instance {X Y : Sets} (f : X ⟶ Y) : Cofibration f := ⟨trivial⟩
private local instance {X Y : Sets} (f : X ⟶ Y) : Fibration f := ⟨trivial⟩

private abbrev j : (Bool : Sets) ⟶ Unit := ↾fun _ ↦ ()
private def P {X : Sets} (f : Bool ⟶ X) : Prop := f false = f true
private theorem post {X Y : Sets} (m : Bool ⟶ X) (g : X ⟶ Y) (h : P m) : P (m ≫ g) := congrArg g h
private theorem test : AllTest j P := by
  intro X f hf
  let same : Unit ⟶ X := ↾fun _ ↦ f true
  have e : f ≫ 𝟙 X = j ≫ same := by ext (b | b); exacts [hf,rfl]
  let q := pushout.inl f j
  let k := pushout.desc (𝟙 X) same e
  have hk : q ≫ k = 𝟙 X := pushout.inl_desc ..
  have _ : Epi j := (epi_iff_surjective _).2 (fun ⟨⟩ ↦ ⟨false,rfl⟩)
  have hr : k ≫ q = 𝟙 _ := (cancel_epi q).1 (by rw [← Category.assoc, hk, Category.id_comp, Category.comp_id])
  exact ⟨show IsIso q from ⟨⟨k,hk,hr⟩⟩⟩

private def ψ : Option Bool → ((Bool : Sets) ⟶ Fin 4)
  | some true => ↾fun b ↦ if b then 2 else 1
  | _ => ↾fun b ↦ if b then 1 else 0
private abbrev f := Sigma.desc ψ

private theorem criterion (h : (Fin 4 : Sets) ⟶ Bool) :
    (∃ b, unit j f ≫ b = h) ↔ h 0 = h 1 ∧ h 1 = h 2 := by
  have im := (localized_mapping (𝟭 Sets) j f (@P) (@post) (show P j from rfl) test (𝟙 (Bool : Sets))).2 h
  change (∃ b, unit j f ≫ b = h) ↔ ∀ i (m : Bool ⟶ Bool), m = mark f i ≫ h ≫ 𝟙 _ → P m at im
  rw [im]; simp only [mark, Sigma.ι_comp_desc, Category.comp_id]
  constructor
  · intro t; exact ⟨t none _ rfl, t (some true) _ rfl⟩
  · rintro ⟨h₀,h₁⟩ (_ | (_ | _)) m rfl; exacts [h₀,h₀,h₁]

-- The second pair rules out a map that would extend across both copies of the first pair.
example : ¬ ∃ b, unit j f ≫ b = (↾fun x : Fin 4 ↦ decide (x = 2)) := by rw [criterion]; decide

-- A nonconstant map on the original four elements extends *uniquely* in this localization.
example : ∃! b, unit j f ≫ b = (↾fun x : Fin 4 ↦ decide (x = 3)) := by
  obtain ⟨b,hb⟩ := (criterion (↾fun x : Fin 4 ↦ decide (x = 3))).2 (by decide)
  have inj := (localized_mapping (𝟭 Sets) j f (@P) (@post) (show P j from rfl) test (𝟙 (Bool : Sets))).1
  exact ⟨b,hb,fun b' hb' ↦ inj (hb'.trans hb.symm)⟩

-- The two actual interval legs at the repeated marks coincide, not just their images under a test map.
example : leg j f none = leg j f (some false) := by
  have _ : Epi j := (epi_iff_surjective _).2 (fun ⟨⟩ ↦ ⟨false,rfl⟩)
  apply (cancel_epi j).1
  rw [← attaching, ← attaching]; simp [mark, f, ψ]

-- With a non-epic interval map, repeated marks do not identify the fresh
-- interval points strictly. Localizing all maps does identify the extensions.
private abbrev start : (Unit : Sets) ⟶ Bool := ↾fun _ ↦ false
private abbrev repeats : copies Bool (Unit : Sets) ⟶ Unit := Sigma.desc fun _ ↦ 𝟙 Unit
private def separate : obj start repeats ⟶ Bool := desc start repeats start
  (fun i ↦ ↾fun t ↦ i && t) (by intro i; ext ⟨⟩; cases i <;> rfl)
private def zero : obj start repeats ⟶ Bool := ↾fun _ ↦ false

example : unit start repeats ≫ separate = unit start repeats ≫ zero ∧ separate ≠ zero ∧
    (⊤ : MorphismProperty Sets).Q.map separate = (⊤ : MorphismProperty Sets).Q.map zero := by
  have old : unit start repeats ≫ separate = unit start repeats ≫ zero := (unit_desc ..).trans rfl
  refine ⟨old, ?_, ?_⟩
  · intro e
    have h := congrArg (leg start repeats true ≫ ·) e
    simp only [separate, leg_desc] at h
    have bad := ConcreteCategory.congr_hom h true
    change true = false at bad
    cases bad
  · let Q := (⊤ : MorphismProperty Sets).Q
    let _ := Localization.inverts Q ⊤ (unit start repeats) trivial
    exact (cancel_epi (Q.map (unit start repeats))).1 (by rw [← Q.map_comp, ← Q.map_comp, old])

end
end LeanFormalizations.LocalizedBatchInversionTests
