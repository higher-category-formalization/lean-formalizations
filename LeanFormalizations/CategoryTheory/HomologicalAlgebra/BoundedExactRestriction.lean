module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.SmallEpiSource
public import Mathlib.Algebra.Homology.ShortComplex.Exact

public section

open CategoryTheory Limits

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The downward step in Stacks 079K. Restricting the last differential of an
exact pair to two subobjects can be completed to an exact pair using a uniformly
bounded subobject of the first term. -/
theorem exists_bounded_exact_restriction {κ κ' : Cardinal.{w}}
    (hBound : ∀ {X Y : C} (p : X ⟶ Y), Epi p →
      HasCardinalLT (Subobject Y) κ →
      ∃ A : Subobject X, HasCardinalLT (Subobject (A : C)) κ' ∧ Epi (A.arrow ≫ p))
    (S : ShortComplex C) (hS : S.Exact)
    {Y Z : C} (i : Y ⟶ S.X₂) (j : Z ⟶ S.X₃) [Mono i]
    (d : Y ⟶ Z) (hd : d ≫ j = i ≫ S.g)
    (hY : HasCardinalLT (Subobject Y) κ) :
    ∃ (X : C) (k : X ⟶ S.X₁) (_ : Mono k) (d' : X ⟶ Y),
      d' ≫ i = k ≫ S.f ∧ HasCardinalLT (Subobject X) κ' ∧
      ∃ hz : d' ≫ d = 0, (ShortComplex.mk d' d hz).Exact := by
  let a : kernel d ⟶ S.cycles :=
    S.liftCycles (kernel.ι d ≫ i) (by rw [Category.assoc, ← hd, kernel.condition_assoc, zero_comp])
  have : Epi S.toCycles := hS.epi_toCycles
  let p : pullback S.toCycles a ⟶ kernel d := pullback.snd _ _
  have : Epi p := inferInstanceAs (Epi (pullback.snd S.toCycles a))
  obtain ⟨A, hA, he⟩ := hBound p inferInstance (Subobject.hasCardinalLT_of_mono hY (kernel.ι d))
  let k := A.arrow ≫ pullback.fst S.toCycles a
  let d' := (A.arrow ≫ p) ≫ kernel.ι d
  have ha : Mono a := mono_of_mono_fac (S.liftCycles_i _ _)
  have hk : Mono k := inferInstanceAs (Mono (A.arrow ≫ pullback.fst S.toCycles a))
  have hz : d' ≫ d = 0 := by simp [d']
  refine ⟨A, k, hk, d', ?_, hA, hz, ?_⟩
  · have hw := pullback.condition (f := S.toCycles) (g := a)
    simp only [d', k, p, Category.assoc]
    rw [← S.toCycles_i, ← Category.assoc (pullback.fst _ _) S.toCycles, hw]
    simp [a]
  · rw [ShortComplex.exact_iff_epi_kernel_lift]
    have heq : kernel.lift d d' hz = A.arrow ≫ p := by
      rw [← cancel_mono (kernel.ι d)]
      simp [d']
    change Epi (kernel.lift d d' hz)
    exact heq ▸ he

#print axioms exists_bounded_exact_restriction

end LeanFormalizations.HomologicalAlgebra
