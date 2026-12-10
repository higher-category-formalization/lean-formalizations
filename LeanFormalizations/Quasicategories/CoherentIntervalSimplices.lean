module

public import LeanFormalizations.Quasicategories.Isofibrations

import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# Nondegenerate simplices of the coherent interval

The coherent interval is the nerve of the codiscrete category on two objects.
Its nondegenerate simplices are alternating sequences, determined by the first
vertex. The proofs of the adjacency criterion, alternating-simplex parity,
zeroth face and uniqueness were adapted from
[Brendan Murphy's isofibration development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Isofibration.lean#L278-L345)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`. This file uses Mathlib's
codiscrete equivalence and exposes an equivalence with both computation rules.
The adapted portions are under the upstream
[Apache-2.0 license](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/LICENSE),
included in `LICENSES/Atoms-Apache-2.0.txt`.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace SSet.coherentIso

/-- Degreewise, a coherent interval simplex is a Boolean assignment to its ordered vertices. -/
@[expose]
def simplexVerticesEquiv (n : ℕ) : coherentIso.{u} _⦋n⦌ ≃ (Fin (n + 1) → Bool) :=
  Codiscrete.equivFunctorToCodiscrete.symm.trans (Equiv.arrowCongr (Equiv.refl _) Equiv.ulift)

/-- A coherent interval simplex is nondegenerate if adjacent vertices always differ. -/
theorem mem_nonDegenerate_iff_adjacent_ne {n : ℕ} (x : coherentIso.{u} _⦋n⦌) :
    x ∈ coherentIso.nonDegenerate n ↔
      ∀ i : Fin n, simplexVerticesEquiv n x i.castSucc ≠ simplexVerticesEquiv n x i.succ := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← not_iff_not, ← mem_degenerate_iff_notMem_nonDegenerate, degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion]
    push Not
    constructor
    · rintro ⟨i, y, rfl⟩
      refine ⟨i, ?_⟩
      change simplexVerticesEquiv n y (i.predAbove i.castSucc) =
        simplexVerticesEquiv n y (i.predAbove i.succ)
      simp
    · rintro ⟨i, h⟩
      refine ⟨i, coherentIso.δ i.castSucc x, (simplexVerticesEquiv (n + 1)).injective ?_⟩
      funext j
      change simplexVerticesEquiv (n + 1) x (i.castSucc.succAbove (i.predAbove j)) =
        simplexVerticesEquiv (n + 1) x j
      by_cases hj : j = i.castSucc
      · subst j
        simp [h]
      · rw [Fin.succAbove_predAbove hj]

/-- The alternating simplex starting at the specified vertex. -/
@[expose]
def alternatingSimplex (start : Bool) (n : ℕ) : coherentIso.{u} _⦋n⦌ :=
  (simplexVerticesEquiv n).symm (fun i ↦ if i.val % 2 = 0 then start else !start)

/-- Vertex evaluation on an alternating simplex is determined by parity. -/
theorem alternatingSimplex_vertices (start : Bool) (n : ℕ) (i : Fin (n + 1)) :
    simplexVerticesEquiv n (alternatingSimplex start n) i =
      if i.val % 2 = 0 then start else !start := by
  simp [alternatingSimplex]

/-- Alternating simplices are nondegenerate in every degree. -/
theorem alternatingSimplex_nonDegenerate (start : Bool) (n : ℕ) :
    alternatingSimplex.{u} start n ∈ coherentIso.nonDegenerate n := by
  rw [mem_nonDegenerate_iff_adjacent_ne]
  intro i
  simp only [alternatingSimplex_vertices, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | cases start <;> decide

/-- Taking the zeroth face of an alternating simplex switches its first vertex. -/
theorem δ_zero_alternatingSimplex (start : Bool) (n : ℕ) :
    coherentIso.δ 0 (alternatingSimplex.{u} start (n + 1)) = alternatingSimplex (!start) n := by
  apply (simplexVerticesEquiv n).injective
  funext i
  change simplexVerticesEquiv.{u} (n + 1) (alternatingSimplex.{u} start (n + 1)) i.succ =
    simplexVerticesEquiv.{u} n (alternatingSimplex.{u} (!start) n) i
  simp only [alternatingSimplex_vertices, Fin.val_succ, Bool.not_not]
  split_ifs <;> first | omega | rfl

/-- The initial vertex determines a nondegenerate simplex, in every degree. -/
@[expose, simps]
def nonDegenerateEquivBool (n : ℕ) :
    {x : coherentIso.{u} _⦋n⦌ // x ∈ coherentIso.nonDegenerate n} ≃ Bool where
  toFun x := simplexVerticesEquiv n x.val 0
  invFun start := ⟨alternatingSimplex start n, alternatingSimplex_nonDegenerate start n⟩
  left_inv x := by
    apply Subtype.ext
    apply (simplexVerticesEquiv n).injective
    funext i
    have hx := (mem_nonDegenerate_iff_adjacent_ne x.val).1 x.property
    induction i using Fin.induction with
    | zero => simp [alternatingSimplex_vertices]
    | succ i ih =>
      have flip : ∀ b c : Bool, b ≠ c → c = !b := by decide
      rw [flip _ _ (hx i), ← ih]
      simp only [alternatingSimplex_vertices, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | omega | simp
  right_inv start := by simp [alternatingSimplex_vertices]

example : (nonDegenerateEquivBool.{u} 2).symm false ≠ (nonDegenerateEquivBool.{u} 2).symm true :=
  fun h ↦ Bool.false_ne_true ((nonDegenerateEquivBool 2).symm.injective h)

end SSet.coherentIso
