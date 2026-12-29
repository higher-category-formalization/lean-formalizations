module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Strict and derived cobase-change tests

The calculation in [HTT A.3.2.13–14](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3281-L3308)
uses two different squares. Changing the target of a marked arrow pushes out the
map of targets along the old unit. Changing the interval pushes out the map of
intervals along the other leg. Left properness applies when that leg is a
cofibration, not merely when the map of intervals is a weak equivalence.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe v u

namespace LeanFormalizations.InversionPushout

variable {M : Type u} [Category.{v} M]
noncomputable section

section Pushouts
variable [HasPushouts M] {A C C' E F : M} (f : A ⟶ C) (s : A ⟶ E)

/-- Change the target of the marked arrow, leaving the interval leg alone. -/
def targetMap {f' : A ⟶ C'} (m : C ⟶ C') (hm : f ≫ m = f') : pushout f s ⟶ pushout f' s :=
  pushout.desc (m ≫ pushout.inl _ _) (pushout.inr _ _) (by rw [← Category.assoc, hm, pushout.condition])

@[reassoc (attr := simp)] theorem inl_targetMap {f' : A ⟶ C'} (m : C ⟶ C') (hm : f ≫ m = f') :
    pushout.inl f s ≫ targetMap f s m hm = m ≫ pushout.inl f' s := pushout.inl_desc ..

@[reassoc (attr := simp)] theorem inr_targetMap {f' : A ⟶ C'} (m : C ⟶ C') (hm : f ≫ m = f') :
    pushout.inr f s ≫ targetMap f s m hm = pushout.inr f' s := pushout.inr_desc ..

/-- The target change is itself the cobase change of `m`. -/
theorem target_isPushout {f' : A ⟶ C'} (m : C ⟶ C') (hm : f ≫ m = f') :
    IsPushout m (pushout.inl f s) (pushout.inl f' s) (targetMap f s m hm) := by
  apply IsPushout.of_left (h₁₁ := f) (v₁₁ := s) (h₂₁ := pushout.inr f s) _
    (inl_targetMap f s m hm).symm (IsPushout.of_hasPushout f s)
  rw [hm, inr_targetMap]; exact IsPushout.of_hasPushout ..

/-- Change the interval, leaving the original target leg alone. -/
def intervalMap {q : A ⟶ F} (w : E ⟶ F) (hw : s ≫ w = q) : pushout f s ⟶ pushout f q :=
  pushout.desc (pushout.inl _ _) (w ≫ pushout.inr _ _) (by rw [← Category.assoc, hw, pushout.condition])

@[reassoc (attr := simp)] theorem inl_intervalMap {q : A ⟶ F} (w : E ⟶ F) (hw : s ≫ w = q) :
    pushout.inl f s ≫ intervalMap f s w hw = pushout.inl f q := pushout.inl_desc ..

@[reassoc (attr := simp)] theorem inr_intervalMap {q : A ⟶ F} (w : E ⟶ F) (hw : s ≫ w = q) :
    pushout.inr f s ≫ intervalMap f s w hw = w ≫ pushout.inr f q := pushout.inr_desc ..

/-- For the interval comparison the attaching leg is `E → C ⨿_A E`. -/
theorem interval_isPushout {q : A ⟶ F} (w : E ⟶ F) (hw : s ≫ w = q) :
    IsPushout w (pushout.inr f s) (pushout.inr f q) (intervalMap f s w hw) := by
  apply IsPushout.of_left (h₁₁ := s) (v₁₁ := f) (h₂₁ := pushout.inl f s) _
    (inr_intervalMap f s w hw).symm (IsPushout.of_hasPushout f s).flip
  rw [hw, inl_intervalMap]; exact (IsPushout.of_hasPushout ..).flip

/-- Varying both the target and the interval gives the same map in either order,
on the original copy of the target and on the adjoined interval. -/
theorem comparison_natural {f' : A ⟶ C'} {q : A ⟶ F} (m : C ⟶ C') (hm : f ≫ m = f')
    (w : E ⟶ F) (hw : s ≫ w = q) :
    intervalMap f s w hw ≫ targetMap f q m hm = targetMap f s m hm ≫ intervalMap f' s w hw := by
  apply pushout.hom_ext <;> simp

end Pushouts

variable [ModelCategory M] {A C C' E F : M}

/-- A trivial cofibration of targets gives a trivial cofibration of pushouts, even
for an interval map `s` which is not cofibrational. -/
theorem target_trivial (f : A ⟶ C) (s : A ⟶ E) {f' : A ⟶ C'} (m : C ⟶ C') (hm : f ≫ m = f')
    [Cofibration m] [WeakEquivalence m] : Cofibration (targetMap f s m hm) ∧ WeakEquivalence (targetMap f s m hm) :=
  (mem_trivialCofibrations_iff _).1 ((trivialCofibrations M).of_isPushout (target_isPushout f s m hm).flip
    (mem_trivialCofibrations m))

/-- A change by a weak equivalence of targets preserves the derived pushout when
`s` is cofibrational. Use the ambient model's original weak equivalences. -/
theorem target_weak [(weakEquivalences M).IsStableUnderCobaseChangeAgainst (cofibrations M)]
    (f : A ⟶ C) (s : A ⟶ E) [Cofibration s] {f' : A ⟶ C'} (m : C ⟶ C') (hm : f ≫ m = f')
    [WeakEquivalence m] : WeakEquivalence (targetMap f s m hm) := by
  let hp := (inferInstance : (weakEquivalences M).IsStableUnderCobaseChangeAgainst (cofibrations M))
  exact (weakEquivalence_iff _).2 ((hp.isStableUnderCobaseChangeAlong _ ((cofibration_iff _).1
    (inferInstance : Cofibration (pushout.inl f s)))).of_isPushout (target_isPushout f s m hm).flip
      ((weakEquivalence_iff _).1 inferInstance))

/-- If the classifying arrow `f` is a cofibration, derived-to-strict comparison is a weak equivalence. -/
theorem interval_weak [(weakEquivalences M).IsStableUnderCobaseChangeAgainst (cofibrations M)]
    (f : A ⟶ C) [Cofibration f] (s : A ⟶ E) {q : A ⟶ F} (w : E ⟶ F) (hw : s ≫ w = q)
    [WeakEquivalence w] : WeakEquivalence (intervalMap f s w hw) := by
  let hp := (inferInstance : (weakEquivalences M).IsStableUnderCobaseChangeAgainst (cofibrations M))
  exact (weakEquivalence_iff _).2 ((hp.isStableUnderCobaseChangeAlong _ ((cofibration_iff _).1
    (inferInstance : Cofibration (pushout.inr f s)))).of_isPushout (interval_isPushout f s w hw).flip
      ((weakEquivalence_iff _).1 inferInstance))

/-- Even for a strict interval `q` not known to be a cofibration, inversion preserves
weak equivalences *between cofibrational marks*. Compare both ends with the same replacement. -/
theorem strictTarget_weak [(weakEquivalences M).IsStableUnderCobaseChangeAgainst (cofibrations M)]
    (f : A ⟶ C) [Cofibration f] (q : A ⟶ F) {f' : A ⟶ C'} [Cofibration f'] (m : C ⟶ C')
    (hm : f ≫ m = f') [WeakEquivalence m] : WeakEquivalence (targetMap f q m hm) := by
  let R := factorizationData (cofibrations M) (trivialFibrations M) q
  let : Cofibration R.i := (cofibration_iff _).2 R.hi
  let : WeakEquivalence R.p := (weakEquivalence_iff _).2 R.hp.2
  let := interval_weak f R.i R.p R.fac
  let := interval_weak f' R.i R.p R.fac
  let := target_weak f R.i m hm
  exact weakEquivalence_of_precomp_of_fac (comparison_natural f R.i m hm R.p R.fac)

/-- Invariance of the property of the *original unit* under a compatible target change. -/
theorem unit_iff_target (f : A ⟶ C) (s : A ⟶ E) {f' : A ⟶ C'} (m : C ⟶ C') (hm : f ≫ m = f')
    [WeakEquivalence m] [WeakEquivalence (targetMap f s m hm)] :
    WeakEquivalence (pushout.inl f s) ↔ WeakEquivalence (pushout.inl f' s) := by
  constructor
  · intro h
    have he : WeakEquivalence (m ≫ pushout.inl f' s) :=
      (inl_targetMap f s m hm) ▸ inferInstanceAs (WeakEquivalence (pushout.inl f s ≫ targetMap f s m hm))
    exact weakEquivalence_of_precomp m _
  · intro h
    have he : WeakEquivalence (pushout.inl f s ≫ targetMap f s m hm) :=
      (inl_targetMap f s m hm).symm ▸ inferInstanceAs (WeakEquivalence (m ≫ pushout.inl f' s))
    exact weakEquivalence_of_postcomp _ (targetMap f s m hm)

/-- A class of marked arrows may be tested at cofibrational classifying maps. -/
def CofTest (q : A ⟶ F) (P : ∀ {X : M}, (A ⟶ X) → Prop) : Prop :=
  ∀ {X : M} (f : A ⟶ X) [Cofibration f], P f → WeakEquivalence (pushout.inl f q)

/-- Strict inversion only at cofibrational marks with fibrant target. -/
def FibrantTest (q : A ⟶ F) (P : ∀ {X : M}, (A ⟶ X) → Prop) : Prop :=
  ∀ {X : M} [IsFibrant X] (f : A ⟶ X) [Cofibration f], P f → WeakEquivalence (pushout.inl f q)

/-- Derived inversion at arbitrary marks; `j` is the interval cofibration in the application. -/
def AllTest (j : A ⟶ E) (P : ∀ {X : M}, (A ⟶ X) → Prop) : Prop :=
  ∀ {X : M} (f : A ⟶ X), P f → WeakEquivalence (pushout.inl f j)

theorem cof_iff_fibrant (q : A ⟶ F) (P : ∀ {X : M}, (A ⟶ X) → Prop)
    (preserve : ∀ {X Y : M} (f : A ⟶ X) (m : X ⟶ Y), P f → P (f ≫ m)) :
    CofTest q P ↔ FibrantTest q P := by
  constructor
  · intro h X _ f _ hf; exact h f hf
  · intro h X f hc hf
    let R := factorizationData (trivialCofibrations M) (fibrations M) (terminal.from X)
    have ci : Cofibration R.i := (cofibration_iff _).2 R.hi.1
    have wi : WeakEquivalence R.i := (weakEquivalence_iff _).2 R.hi.2
    have rp : Fibration R.p := (fibration_iff _).2 R.hp
    have hz : IsFibrant R.Z := (isFibrant_iff_of_isTerminal R.p terminalIsTerminal).2 rp
    let ht := (target_trivial f q R.i rfl).2
    exact (unit_iff_target f q R.i rfl).2 (h (f ≫ R.i) (preserve f R.i hf))

theorem cof_iff_all [(weakEquivalences M).IsStableUnderCobaseChangeAgainst (cofibrations M)]
    {q : A ⟶ F} (j : A ⟶ E) [Cofibration j] (w : E ⟶ F) [WeakEquivalence w] (hw : j ≫ w = q)
    (P : ∀ {X : M}, (A ⟶ X) → Prop)
    (reflect : ∀ {X Y : M} (f : A ⟶ X) (m : X ⟶ Y) [Fibration m] [WeakEquivalence m], P (f ≫ m) → P f) :
    CofTest q P ↔ AllTest j P := by
  have same {X : M} (f : A ⟶ X) [Cofibration f] :
      WeakEquivalence (pushout.inl f j) ↔ WeakEquivalence (pushout.inl f q) := by
    let he := interval_weak f j w hw
    constructor
    · intro _; rw [← inl_intervalMap f j w hw]; infer_instance
    · intro _; exact weakEquivalence_of_postcomp_of_fac (inl_intervalMap f j w hw)
  constructor
  · intro h X f hf
    let R := factorizationData (cofibrations M) (trivialFibrations M) f
    have ci : Cofibration R.i := (cofibration_iff _).2 R.hi
    have rp : Fibration R.p := (fibration_iff _).2 R.hp.1
    have wp : WeakEquivalence R.p := (weakEquivalence_iff _).2 R.hp.2
    have hri := reflect R.i R.p (R.fac.symm ▸ hf)
    let ht := target_weak R.i j R.p R.fac
    exact (unit_iff_target R.i j R.p R.fac).1 ((same R.i).2 (h R.i hri))
  · intro h X f _ hf; exact (same f).1 (h f hf)

end
end LeanFormalizations.InversionPushout
