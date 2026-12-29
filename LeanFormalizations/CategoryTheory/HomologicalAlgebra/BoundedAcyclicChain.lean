module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.BoundedExactRestriction
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

public section

open CategoryTheory Limits

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace BoundedAcyclicChain

variable (K : ChainComplex C ℕ) (bound : ℕ → Cardinal.{w})

structure Term (n : ℕ) where
  X : C
  ι : X ⟶ K.X n
  mono : Mono ι
  small : HasCardinalLT (Subobject X) (bound n)

attribute [instance] Term.mono

structure Incoming {n : ℕ} (A : Term K bound n) where
  lower : Term K bound (n + 1)
  d : lower.X ⟶ A.X
  comm : d ≫ A.ι = lower.ι ≫ K.d (n + 1) n

variable {K bound}

private theorem exactAt_succ_iff (K : ChainComplex C ℕ) (n : ℕ) :
    K.ExactAt (n + 1) ↔ (K.sc' (n + 2) (n + 1) n).Exact :=
  K.exactAt_iff' _ _ _
    ((ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk _ _ rfl))
    ((ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk _ _ rfl))

variable (hBound : ∀ (n : ℕ) {X Y : C} (p : X ⟶ Y), Epi p →
  HasCardinalLT (Subobject Y) (bound (n + 1)) →
  ∃ A : Subobject X, HasCardinalLT (Subobject (A : C)) (bound (n + 2)) ∧
    Epi (A.arrow ≫ p))

include hBound in
private theorem exists_next (hK : K.Acyclic) {n : ℕ}
    {A : Term K bound n} (e : Incoming K bound A) :
    ∃ e' : Incoming K bound e.lower,
      ∃ hz : e'.d ≫ e.d = 0, (ShortComplex.mk e'.d e.d hz).Exact := by
  let S := K.sc' (n + 2) (n + 1) n
  have hS : S.Exact :=
    (exactAt_succ_iff K n).mp (hK (n + 1))
  obtain ⟨X, k, hk, d, hc, hs, hz, he⟩ :=
    exists_bounded_exact_restriction (hBound n) S hS
      e.lower.ι A.ι e.d e.comm e.lower.small
  exact ⟨⟨⟨X, k, hk, hs⟩, d, hc⟩, hz, he⟩

variable (hK : K.Acyclic) {A : Term K bound 0} (first : Incoming K bound A)

private noncomputable def edges : (n : ℕ) → Σ A : Term K bound n, Incoming K bound A
  | 0 => ⟨A, first⟩
  | n + 1 =>
    let prev := edges n
    ⟨prev.2.lower, (exists_next hBound hK prev.2).choose⟩

private theorem edges_exact (n : ℕ) :
    ∃ hz : (edges hBound hK first (n + 1)).2.d ≫ (edges hBound hK first n).2.d = 0,
      (ShortComplex.mk (edges hBound hK first (n + 1)).2.d (edges hBound hK first n).2.d
        hz).Exact :=
  (exists_next hBound hK (edges hBound hK first n).2).choose_spec

include hBound hK in
/-- Continue an exact top edge of a natural-number chain complex downwards, choosing
bounded terms inside each term of the ambient acyclic complex. -/
theorem exists_acyclic_chain [Epi first.d] :
    ∃ (L : ChainComplex C ℕ) (i : L ⟶ K) (_ : ∀ n, Mono (i.f n)),
      L.Acyclic ∧ (∀ n, HasCardinalLT (Subobject (L.X n)) (bound n)) ∧
        (∃ e : L.X 1 ≅ first.lower.X, i.f 1 = e.hom ≫ first.lower.ι) := by
  let edge := edges hBound hK first
  let L := ChainComplex.of (fun n ↦ (edge n).1.X) (fun n ↦ (edge n).2.d)
    (fun n ↦ (edges_exact hBound hK first n).choose)
  have hd (n : ℕ) : L.d (n + 1) n = (edge n).2.d :=
    ChainComplex.of_d (fun n ↦ (edge n).1.X) (fun n ↦ (edge n).2.d) n
  let i : L ⟶ K := ChainComplex.ofHom (fun n ↦ (edge n).1.ι) (fun n ↦ by
    rw [hd]
    exact (edge n).2.comm.symm)
  refine ⟨L, i, fun n ↦ (edge n).1.mono,
    ?_, fun n ↦ (edge n).1.small, ⟨Iso.refl _, by exact (Category.id_comp _).symm⟩⟩
  intro n
  cases n with
  | zero =>
    rw [L.exactAt_iff' 1 0 0
      ((ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk _ _ rfl))
      ((ComplexShape.down ℕ).next_eq_self' 0 (by simp [ComplexShape.down_Rel]))]
    apply (ShortComplex.exact_iff_epi _ (L.shape 0 0 (by decide))).2
    change Epi (L.d 1 0)
    rw [hd]
    exact inferInstanceAs (Epi first.d)
  | succ n =>
    rw [exactAt_succ_iff L n]
    let S := ShortComplex.mk (edge (n + 1)).2.d (edge n).2.d
      (edges_exact hBound hK first n).choose
    have hS : S.Exact := (edges_exact hBound hK first n).choose_spec
    have e : S ≅ ShortComplex.mk (L.d (n + 2) (n + 1)) (L.d (n + 1) n) (L.d_comp_d _ _ _) :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change 𝟙 (L.X (n + 2)) ≫ L.d (n + 2) (n + 1) =
            (edge (n + 1)).2.d ≫ 𝟙 (L.X (n + 1))
          rw [Category.id_comp, Category.comp_id, hd])
        (by
          change 𝟙 (L.X (n + 1)) ≫ L.d (n + 1) n = (edge n).2.d ≫ 𝟙 (L.X n)
          rw [Category.id_comp, Category.comp_id, hd])
    exact (ShortComplex.exact_iff_of_iso e).mp hS

end BoundedAcyclicChain

#print axioms BoundedAcyclicChain.exists_acyclic_chain

end LeanFormalizations.HomologicalAlgebra
