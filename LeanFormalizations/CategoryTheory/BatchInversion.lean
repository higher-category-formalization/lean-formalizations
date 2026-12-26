module

public import LeanFormalizations.CategoryTheory.InversionPushout
public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Simultaneous attachment of a family of intervals

[HTT A.3.5.1–5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=910) attaches
one interval for every specified mark. The legs keep their family indices,
even for coinciding marks. A single-mark trivial-cofibration test implies
the batch test by lifting, without well-ordering the family.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe w v u

namespace LeanFormalizations.BatchInversion

open InversionPushout
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : Type u} [Category.{v} M] {I : Type w} [HasCoproductsOfShape I M]
  {A E C D : M}

abbrev copies (I : Type w) (A : M) [HasCoproductsOfShape I M] := ∐ fun _ : I ↦ A

/-- The coproduct of the actual interval maps. -/
abbrev family (I : Type w) [HasCoproductsOfShape I M] (j : A ⟶ E) : copies I A ⟶ copies I E :=
  Limits.Sigma.map fun _ : I ↦ j

variable (j : A ⟶ E) (f : copies I A ⟶ C)

abbrev mark (i : I) : A ⟶ C := Sigma.ι (fun _ : I ↦ A) i ≫ f

variable [HasPushouts M]

abbrev obj := pushout f (family I j)
abbrev unit : C ⟶ obj j f := pushout.inl _ _
abbrev leg (i : I) : E ⟶ obj j f := Sigma.ι (fun _ : I ↦ E) i ≫ pushout.inr _ _

@[reassoc] theorem attaching (i : I) : mark f i ≫ unit j f = j ≫ leg j f i := by
  change (Sigma.ι (fun _ : I ↦ A) i ≫ f) ≫ pushout.inl _ _ = _
  rw [Category.assoc, pushout.condition, ← Category.assoc, Limits.Sigma.ι_map]
  exact Category.assoc ..

/-- Glue an actual map out of the batch pushout, retaining the map on every slot. -/
def desc (a : C ⟶ D) (b : I → (E ⟶ D)) (h : ∀ i, mark f i ≫ a = j ≫ b i) : obj j f ⟶ D :=
  pushout.desc a (Sigma.desc b) (by apply Sigma.hom_ext; intro i; simpa [mark] using h i)

@[reassoc (attr := simp)] theorem unit_desc (a : C ⟶ D) (b : I → (E ⟶ D)) (h) :
    unit j f ≫ desc j f a b h = a := pushout.inl_desc ..

@[reassoc (attr := simp)] theorem leg_desc (a : C ⟶ D) (b : I → (E ⟶ D)) (h) (i : I) :
    leg j f i ≫ desc j f a b h = b i := by simp [leg, desc]

theorem hom_ext {p q : obj j f ⟶ D} (h : unit j f ≫ p = unit j f ≫ q)
    (e : ∀ i, leg j f i ≫ p = leg j f i ≫ q) : p = q := by
  apply pushout.hom_ext h; apply Sigma.hom_ext; intro i; simpa only [leg, Category.assoc] using e i

section Model
variable [ModelCategory M] [Cofibration j]

/-- If all single attachments are trivial cofibrations then so is the batch unit.
Each diagonal agrees with the same original top map on `C`. -/
theorem unit_weak (h : ∀ i, WeakEquivalence (pushout.inl (mark f i) j)) : WeakEquivalence (unit j f) := by
  have ht : (fibrations M).llp (unit j f) := by
    intro X Y p hp
    let _ : Fibration p := (fibration_iff p).2 hp
    constructor
    intro a b sq
    have liftSlot (i : I) : ∃ l : E ⟶ X, j ≫ l = mark f i ≫ a ∧ l ≫ p = leg j f i ≫ b := by
      let m := mark f i
      let t := pushout.desc (unit j f ≫ b) (leg j f i ≫ b) (by simpa only [← Category.assoc] using congrArg (· ≫ b) (attaching j f i))
      let s : CommSq a (pushout.inl m j) p t := ⟨sq.w.trans (pushout.inl_desc ..).symm⟩
      let _ : WeakEquivalence (pushout.inl m j) := h i
      refine ⟨pushout.inr m j ≫ s.lift, ?_, ?_⟩
      · rw [← Category.assoc, ← pushout.condition, Category.assoc, s.fac_left]
      · rw [Category.assoc, s.fac_right]; exact pushout.inr_desc ..
    choose l h₁ h₂ using liftSlot
    refine CommSq.HasLift.mk' ⟨desc j f a l (fun i ↦ (h₁ i).symm), unit_desc .., hom_ext j f ?_ (fun i ↦ ?_)⟩
    · rw [unit_desc_assoc, sq.w]
    · rw [← Category.assoc, leg_desc, h₂]
  rw [fibrations_llp] at ht
  exact (mem_trivialCofibrations_iff _).1 ht |>.2

/-- For a fibrant target a mark satisfying the single-mark test extends across the interval. -/
theorem single_extension [IsFibrant D] (m : A ⟶ D) [WeakEquivalence (pushout.inl m j)] :
    ∃ b : E ⟶ D, j ≫ b = m := by
  let sq : CommSq (𝟙 D) (pushout.inl m j) (terminal.from D) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine ⟨pushout.inr m j ≫ sq.lift, ?_⟩
  rw [← Category.assoc, ← pushout.condition, Category.assoc, sq.fac_left, Category.comp_id]

variable (P : ∀ {X : M}, (A ⟶ X) → Prop)
  (post : ∀ {X Y : M} (m : A ⟶ X) (p : X ⟶ Y), P m → P (m ≫ p)) (hj : P j) (test : AllTest j P)

include post hj test in
/-- Strict extensions into fibrant targets, tested on the specified original marks. -/
theorem strict_iff [IsFibrant D] (a : C ⟶ D) :
    (∃ b : obj j f ⟶ D, unit j f ≫ b = a) ↔ ∀ i, P (mark f i ≫ a) := by
  constructor
  · rintro ⟨b,rfl⟩ i
    rw [← Category.assoc, attaching, Category.assoc]; exact post _ _ hj
  · intro h
    have e (i : I) : ∃ b : E ⟶ D, j ≫ b = mark f i ≫ a := by
      let _ := test _ (h i); exact single_extension j _
    choose b hb using e
    exact ⟨desc j f a b (fun i ↦ (hb i).symm), unit_desc ..⟩

include post hj test in
/-- The unit for attaching the same slots a second time is a weak equivalence:
the first attachment made each individual mark satisfy `P`. -/
theorem second_weak : WeakEquivalence (unit j (f ≫ unit j f)) := by
  apply unit_weak; intro i; apply test
  rw [show mark (f ≫ unit j f) i = j ≫ leg j f i from (Category.assoc ..).symm.trans (attaching j f i)]
  exact post _ _ hj

end Model
end
end LeanFormalizations.BatchInversion
