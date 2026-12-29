module

public import RiehlVerity.InfinityCosmos.WalkingComputad
public import RiehlVerity.InfinityCosmos.WalkingAdjunctionRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

/-!
# The fillable parent for an arrow ending at plus

Riehl–Verity, [*Homotopy coherent adjunctions*, pp. 832–834](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=31),
Definition 4.1.1 and Lemma 4.1.4. The word starts at the codomain.
Double the last line of a, prepend a turn at the missing level and
take the last face to recover f a. For uniqueness, reduction only
deletes letters. An interior plus in the result therefore forces the
face index. The first turn cannot disappear if its level occurs only
once and is unaffected by the last cut. Undoing the last cut on the
remaining suffix then recovers the whole word.

Mathlib [nondegenerate simplices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Degenerate.lean#L47-L115)
by Joël Riou (copyright (c) 2025) and
[finite ordinal cuts and sections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Fin/SuccPred.lean#L748-L892)
by Eric Rodriguez (copyright (c) 2022). All rights reserved. Mathlib is
licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction

open Sign PairReduction

variable {n : ℕ} {s t : Sign}

namespace Arrow

/-- Each interior level must occur. -/
def Nondegenerate (a : Arrow n s t) : Prop :=
  ∀ i : Fin n, i.castSucc.succ ∈ a.word

/-- Definition 4.1.1 for arrows whose codomain is minus. The first
turn must not recur, including at the final endpoint. -/
def Fillable (a : Arrow n s minus) : Prop :=
  a.Nondegenerate ∧ a.Atomic ∧ ∃ k xs, a.tail = k :: xs ∧ k ∉ xs

/-- The depth, including the convention that f in degree zero has depth one. -/
def depth (a : Arrow n s minus) := a.tail.headD 0

end Arrow

theorem nondegenerate_iff (x y : Adj.{u}) (a : (x ⟶[SSet] y) _⦋n⦌) :
    a ∈ (x ⟶[SSet] y).nonDegenerate n ↔ (arrows x y n a).Nondegenerate := by
  cases n with
  | zero =>
    rw [SSet.nonDegenerate_zero]
    exact iff_of_true (Set.mem_univ _) (fun i ↦ Fin.elim0 i)
  | succ n =>
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
    simp only [Set.mem_iUnion, Set.mem_range, not_exists]
    refine forall_congr' fun i ↦ ?_
    constructor
    · intro h
      by_contra e
      obtain ⟨b, hb⟩ := ((arrows x y _ a).range_sigma_iff i).mpr e
      apply h ((arrows x y n).symm b)
      apply (arrows x y _).injective
      rw [SimplicialObject.σ, arrows_map, Equiv.apply_symm_apply]
      exact hb
    · rintro h b rfl
      rw [SimplicialObject.σ, arrows_map] at h
      exact ((arrows x y n b).missing_sigma i) h

namespace Arrow

/-- The marked left adjoint as a constant n-arrow. -/
def left (n : ℕ) : Arrow n plus minus :=
  ⟨[level n plus], by simp [Alternates, turn, level, Fin.lt_def], rfl⟩

theorem left_generator {T : SSet.{u}} (k : T _⦋n⦌) :
    arrows high low n ((SSet.const generators.left).app _ k) = left n := by
  apply word_injective
  change (arrows high low n ((high ⟶[SSet.{u}] low).map
    (⦋n⦌.const ⦋0⦌ 0).op generators.left)).word = _
  rw [word_map]
  let p := ⦋n⦌.const ⦋0⦌ 0
  change reduce ([level 0 minus, level 0 plus].map (Interval.cut p)) = _
  rw [List.map_cons, List.map_cons, List.map_nil,
    show Interval.cut p (level 0 minus) = level n minus from (Interval.endpoints p).1,
    show Interval.cut p (level 0 plus) = level n plus from (Interval.endpoints p).2]
  exact (left n).normal.reduce_eq


abbrev parentLevel (n : ℕ) := (Fin.last (n + 1)).castSucc

private theorem doubled_tail (a : Arrow n s plus) :
    (a.act (σ (Fin.last n))).tail = a.tail.map (parentLevel n).succAbove :=
  (List.cons.inj (a.word_sigma (Fin.last n))).2

private theorem gap_absent (a : Arrow n s plus) :
    parentLevel n ∉ (a.act (σ (Fin.last n))).tail := by
  intro h
  exact a.missing_sigma (Fin.last n) (List.mem_cons_of_mem _ h)

private theorem doubled_nonempty (a : Arrow n s plus) (h : a.Atomic) :
    (a.act (σ (Fin.last n))).tail ≠ [] :=
  fun e ↦ (h.sigma (Fin.last n)).1 ((isIdentity_iff _).mpr e)

/-- Insert the bottom line, then add the turn at the new level. -/
noncomputable def plusParent (a : Arrow n s plus) (ha : a.Atomic) : Arrow (n + 1) s minus where
  tail := parentLevel n :: (a.act (σ (Fin.last n))).tail
  strict := by
    refine ⟨by change 0 < n + 1; omega, ?_⟩
    have h := (a.act (σ (Fin.last n))).strict
    have hm := gap_absent a
    cases e : (a.act (σ (Fin.last n))).tail with
    | nil => trivial
    | cons l ls =>
      rw [e, Alternates] at h
      rw [e, List.mem_cons, not_or] at hm
      refine ⟨?_, h.2⟩
      have hl : l.val < n + 2 := h.1
      have hne : n + 1 ≠ l.val := fun eq ↦ hm.1 (Fin.ext eq)
      change l.val < n + 1
      omega
  last := by
    have h := (a.act (σ (Fin.last n))).last
    cases e : (a.act (σ (Fin.last n))).tail with
    | nil => exact (doubled_nonempty a ha e).elim
    | cons l ls =>
      rw [e] at h
      exact h

theorem plusParent_fillable (a : Arrow n s plus) (ha : a.Atomic) (hn : a.Nondegenerate) :
    (plusParent a ha).Fillable := by
  refine ⟨?_, (atomic_iff _).mpr ⟨?_, ?_⟩, parentLevel n, _, rfl, gap_absent a⟩
  · intro i
    change i.castSucc.succ ∈ level _ minus :: parentLevel n :: (a.act (σ (Fin.last n))).tail
    refine List.mem_cons_of_mem _ ?_
    cases i using Fin.lastCases with
    | last => exact List.mem_cons_self
    | cast j =>
      refine List.mem_cons_of_mem _ ?_
      rw [doubled_tail]
      have h := hn j
      rw [word, List.mem_cons] at h
      refine List.mem_map.mpr ⟨j.castSucc.succ, h.resolve_left (by
        simp [level, Fin.ext_iff]; omega), ?_⟩
      exact Fin.succAbove_castSucc_of_lt _ _ (by change j.val + 1 < n + 1; omega)
  · rw [isIdentity_iff]
    exact List.cons_ne_nil _ _
  · intro r
    have h := ((atomic_iff _).mp (ha.sigma (Fin.last n))).2 r
    change level _ r ∉ (parentLevel n :: (a.act (σ (Fin.last n))).tail).dropLast
    unfold interior at h
    rw [List.dropLast_cons_of_ne_nil (doubled_nonempty a ha), List.mem_cons]
    exact not_or.mpr ⟨by cases r <;> simp [level, parentLevel, Fin.ext_iff], h⟩


private theorem cut_face (i : Fin (n + 2)) :
    Interval.cut (δ i) = i.predAbove :=
  funext fun j ↦ congr_toOrderHom_apply (Interval.ir_δ i) j

theorem plusParent_face (a : Arrow n s plus) (ha : a.Atomic) :
    (plusParent a ha).act (δ (Fin.last (n + 1))) = a.comp (left n) := by
  apply word_injective
  rw [word_act, cut_face]
  change reduce ((0 :: parentLevel n :: (a.act (σ (Fin.last n))).tail).map _) = _
  rw [doubled_tail, List.map_cons, List.map_cons, Fin.predAbove_right_zero, parentLevel,
    Fin.predAbove_last_castSucc, List.map_map,
    show (Fin.last (n + 1)).predAbove ∘ (Fin.last (n + 1)).castSucc.succAbove = id from
      funext (Fin.predAbove_succAbove _), List.map_id]
  exact (a.comp (left n)).normal.reduce_eq

theorem plusParent_width (a : Arrow n s plus) (ha : a.Atomic) :
    (plusParent a ha).width = a.width + 1 :=
  congrArg Nat.succ (a.width_sigma (Fin.last n))

theorem plusParent_depth (a : Arrow n s plus) (ha : a.Atomic) :
    (plusParent a ha).depth.val = n + 1 := rfl

private theorem step_sublist {α : Type} {xs ys : List α} (h : Step xs ys) : List.Sublist ys xs := by
  induction h with
  | cancel a l => exact ((List.Sublist.refl _).cons a).cons a
  | cons a _ ih => exact ih.cons_cons a

private theorem reduced_sublist {α : Type} [DecidableEq α] (xs : List α) :
    List.Sublist (reduce xs) xs := by
  suffices ∀ ys, Relation.ReflTransGen Step xs ys → List.Sublist ys xs from this _ (steps_reduce _)
  intro ys h
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact (step_sublist h).trans ih

private theorem before_end {α : Type} {x : α} {xs ys : List α} (h : List.Sublist (x :: xs) ys)
    (hx : xs ≠ []) : x ∈ ys.dropLast := by
  generalize he : x :: xs = zs at h
  induction h with
  | slnil => contradiction
  | @cons l r z sub ih =>
    have hne : r ≠ [] := by
      intro hr
      subst r
      rw [← he] at sub
      cases sub
    rw [List.dropLast_cons_of_ne_nil hne]
    exact List.mem_cons_of_mem _ (ih he)
  | @cons_cons l r z sub ih =>
    cases he
    have hne : r ≠ [] := by
      intro hr
      subst r
      exact hx (List.eq_nil_of_sublist_nil sub)
    rw [List.dropLast_cons_of_ne_nil hne]
    exact List.mem_cons_self


private theorem reduce_tail {α : Type} [DecidableEq α] (x : α) (xs ys : List α)
    (h : reduce (x :: xs) = x :: ys) : reduce xs = ys := by
  have e := congrArg (push x) h
  rw [reduce, Normal.push_push _ (normal_reduce _), push, ite_eq_left rfl] at e
  exact e

private theorem face_tail {a : Arrow n s plus} {b : Arrow (n + 1) s minus}
    {i : Fin (n + 2)} (h : b.act (δ i) = a.comp (left n)) :
    reduce (b.tail.map i.predAbove) = Fin.last (n + 1) :: a.tail := by
  have hw := congrArg word h
  rw [word_act, cut_face, word, List.map_cons, show level (n+1) minus = 0 from rfl,
    Fin.predAbove_right_zero] at hw
  exact reduce_tail 0 _ _ hw

/-- An interior plus survives in the prescribed composite. Only the
last face can create it in an atomic word, even allowing cancellation. -/
theorem plus_face_index {a : Arrow n s plus} (ha : a.Atomic)
    {b : Arrow (n + 1) s minus} (hb : b.Atomic)
    {i : Fin (n + 2)} (h : b.act (δ i) = a.comp (left n)) : i = Fin.last (n + 1) := by
  have sub := reduced_sublist (b.tail.map i.predAbove)
  rw [face_tail h] at sub
  have hm := before_end sub (fun e ↦ ha.1 (a.isIdentity_iff.mpr e))
  rw [← List.map_dropLast, List.mem_map] at hm
  obtain ⟨x, hx, he⟩ := hm
  have hx' : x ≠ Fin.last (n + 2) :=
    fun e ↦ ((atomic_iff _).mp hb).2 plus (show Fin.last (n + 2) ∈ b.tail.dropLast from e ▸ hx)
  apply Fin.ext
  have hxv : x.val ≠ n + 2 := fun e ↦ hx' (Fin.ext e)
  rw [Fin.val_last]
  rw [Fin.predAbove] at he
  split at he
  · have h₁ := congrArg Fin.val he
    simp only [Fin.val_pred, Fin.val_last] at h₁
    omega
  · have h₁ := congrArg Fin.val he
    simp only [Fin.coe_castPred, Fin.val_last] at h₁
    rename_i hj
    rw [Fin.lt_def, Fin.val_castSucc] at hj
    omega

private theorem last_fiber {k j : Fin (n + 3)}
    (h : (Fin.last (n + 1)).predAbove k = (Fin.last (n + 1)).predAbove j)
    (hk : k ≠ parentLevel n) (hk' : k ≠ Fin.last (n + 2)) : k = j := by
  have hkv : k.val ≠ n + 1 := fun e ↦ hk (Fin.ext e)
  apply Fin.ext
  rw [Fin.predAbove_last_of_ne_last hk', Fin.predAbove_last_apply] at h
  split at h <;> have e := congrArg Fin.val h <;>
    simp only [Fin.coe_castPred, Fin.val_last] at e <;> omega

private theorem first_turn {a : Arrow n s plus} {b : Arrow (n + 1) s minus}
    (h : b.act (δ (Fin.last (n + 1))) = a.comp (left n))
    {k : Fin (n + 3)} {xs : List (Fin (n + 3))}
    (ht : b.tail = k :: xs) (hxs : k ∉ xs) (ha : a.Atomic) (hb : b.Atomic) :
    k = parentLevel n := by
  have e := face_tail h
  rw [ht, List.map_cons] at e
  have hn : xs ≠ [] := by
    rintro rfl
    rw [List.map_nil, reduce, reduce, push] at e
    exact ha.1 (a.isIdentity_iff.mpr (List.cons.inj e).2.symm)
  have hk' : k ≠ Fin.last (n + 2) := by
    intro eq
    apply ((atomic_iff _).mp hb).2 plus
    rw [interior, ht, List.dropLast_cons_of_ne_nil hn, eq]
    exact List.mem_cons_self
  by_contra hk
  let p := (Fin.last (n + 1)).predAbove
  have missing : p k ∉ reduce (xs.map p) := by
    intro hm
    obtain ⟨j, hj, he⟩ := List.mem_map.mp ((reduced_sublist _).subset hm)
    exact hxs ((last_fiber he.symm hk hk') ▸ hj)
  have hh : push (p k) (reduce (xs.map p)) = p k :: reduce (xs.map p) := by
    cases hr : reduce (xs.map p) with
    | nil => rfl
    | cons j ys =>
      rw [hr, List.mem_cons] at missing
      rw [push, ite_eq_right (not_or.mp missing).1]
  change push (p k) (reduce (xs.map p)) = _ at e
  rw [hh] at e
  exact hk' (last_fiber ((List.cons.inj e).1.trans Fin.predAbove_right_last.symm) hk hk')


/-- No other fillable parent is possible, irrespective of width or face index. -/
theorem plusParent_unique {a : Arrow n s plus} (ha : a.Atomic)
    {b : Arrow (n + 1) s minus} (hb : b.Fillable)
    {i : Fin (n + 2)} (h : b.act (δ i) = a.comp (left n)) :
    i = Fin.last (n + 1) ∧ b = plusParent a ha := by
  have hi := plus_face_index ha hb.2.1 h
  subst i
  obtain ⟨_, hb, k, xs, ht, hxs⟩ := hb
  have hk := first_turn h ht hxs ha hb
  subst k
  have e := face_tail h
  rw [ht, List.map_cons, parentLevel, Fin.predAbove_last_castSucc] at e
  have et := reduce_tail _ _ _ e
  have hs : Normal xs := by
    have hn := b.normal.tail
    change Normal b.tail at hn
    rw [ht] at hn
    exact hn.tail
  have inv : xs.map ((parentLevel n).succAbove ∘ (Fin.last (n + 1)).predAbove) = xs.map id :=
    List.map_congr_left fun x hx ↦ Fin.succAbove_predAbove (fun h ↦ hxs (show (Fin.last (n + 1)).castSucc ∈ xs from h ▸ hx))
  have ee := reduce_map_reduce (parentLevel n).succAbove (xs.map (Fin.last (n + 1)).predAbove)
  have hc := (a.act (σ (Fin.last n))).normal.tail
  change Normal (a.act (σ (Fin.last n))).tail at hc
  rw [et, ← doubled_tail, hc.reduce_eq, List.map_map, inv, List.map_id, hs.reduce_eq] at ee
  refine ⟨rfl, Arrow.ext ?_⟩
  exact ht.trans (congrArg (parentLevel n :: ·) ee.symm)

/-- Lemma 4.1.4, uniqueness among all fillable arrows. -/
theorem existsUnique_plusParent (a : Arrow n s plus) (ha : a.Atomic) (hn : a.Nondegenerate) :
    ∃! b : Arrow (n + 1) s minus, b.Fillable ∧
      ∃ i : Fin (n + 2), b.act (δ i) = a.comp (left n) := by
  refine ⟨plusParent a ha, ⟨plusParent_fillable a ha hn, _, plusParent_face a ha⟩, ?_⟩
  rintro b ⟨hb, i, e⟩
  exact (plusParent_unique ha hb e).2

end Arrow

/-- Lemma 4.1.4 in the simplicial homs of Adj. Both the marked arrow f
and the operation of taking the face are the actual simplicial ones. -/
theorem fillable_parent_over_plus {x : Adj.{u}} (a : (x ⟶[SSet] high) _⦋n⦌)
    (ha : (arrows x high n a).Atomic) (hn : a ∈ (x ⟶[SSet] high).nonDegenerate n) :
    let fa := (eComp SSet x high low).app _ (a, (SSet.const generators.left).app _ a)
    ∃ b : (x ⟶[SSet] low) _⦋n + 1⦌,
      (arrows x low (n + 1) b).Fillable ∧
      b ∈ (x ⟶[SSet] low).nonDegenerate (n + 1) ∧
      (arrows x low (n + 1) b).width = (arrows x high n a).width + 1 ∧
      (arrows x low (n + 1) b).depth.val = n + 1 ∧
      (x ⟶[SSet] low).δ (Fin.last (n + 1)) b = fa ∧
      ∀ (c : (x ⟶[SSet] low) _⦋n + 1⦌) (i : Fin (n + 2)),
        (arrows x low (n + 1) c).Fillable → (x ⟶[SSet] low).δ i c = fa →
        c = b ∧ i = Fin.last (n + 1) := by
  intro fa
  let A : Arrow n (objects x) plus := arrows x high n a
  let B := A.plusParent ha
  have hB := A.plusParent_fillable ha ((nondegenerate_iff _ _ _).mp hn)
  have ef : arrows x low n fa = A.comp (Arrow.left n) := by
    unfold fa
    rw [arrows_comp, Arrow.left_generator]
    rfl
  refine ⟨(arrows x low _).symm B, ?_⟩
  rw [nondegenerate_iff]
  refine ⟨hB, hB.1, A.plusParent_width ha, rfl, ?_, ?_⟩
  · apply (arrows x low n).injective
    rw [SimplicialObject.δ, arrows_map, ef]
    exact A.plusParent_face ha
  · intro c i hc hi
    have e := congrArg (arrows x low n) hi
    rw [SimplicialObject.δ, arrows_map, ef] at e
    obtain ⟨j, p⟩ := Arrow.plusParent_unique (a := A) ha hc e
    exact ⟨(arrows x low _).eq_symm_apply.mpr p, j⟩

end LeanFormalizations.WalkingAdjunction
