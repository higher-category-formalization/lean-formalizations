module

public import LeanFormalizations.InfinityCosmos.WalkingPairReduction
public import Mathlib.Data.List.Defs
public import Mathlib.Basic.ExistsUnique

/-!
# Splicing two words at a common line

Word-level step for Riehl–Verity, *Homotopy coherent adjunctions and the
formal theory of monads*, Proposition 3.2.2. The two alphabets are levels on
opposite sides of the common line. Each restriction remembers individual
letters on one side and replaces each run on the other side by one marker.
Agreement on the common line means equal compressed binary words. This
calculation concerns words without equal neighbours, before imposing the
strict alternating inequalities and signed endpoints.
-/

@[expose] public section

namespace LeanFormalizations.WalkingAdjunction.Splice

open PairReduction

universe u v w

variable {A : Type u} {B : Type v} {C : Type w}

private def put [DecidableEq B] (b : B) (ys : List B) : List B :=
  if ys.head? = some b then ys else b :: ys

private theorem put_head [DecidableEq B] (b : B) (ys : List B) :
    (put b ys).head? = some b := by
  unfold put
  split
  · assumption
  · rfl

/-- Project letters and keep one representative per maximal constant run. -/
def project [DecidableEq B] (f : A → B) (xs : List A) : List B :=
  (xs.map f).destutter (· ≠ ·)

private theorem project_head [DecidableEq B] (f : A → B) (xs : List A) :
    (project f xs).head? = xs.head?.map f := by
  suffices ∀ (ys : List B) (y : B), (ys.destutter' (· ≠ ·) y).head? = some y by
    cases xs with
    | nil => rfl
    | cons x xs => exact this (xs.map f) (f x)
  intro ys
  induction ys with
  | nil => intro; rfl
  | cons y ys ih =>
    intro b
    rw [List.destutter']
    split
    · rfl
    · exact ih _

private theorem project_cons [DecidableEq B] (f : A → B) (x : A) (xs : List A) :
    project f (x :: xs) = put (f x) (project f xs) := by
  rw [put, project_head]
  cases xs with
  | nil => rfl
  | cons y ys =>
    change ((f y :: ys.map f).destutter' (· ≠ ·) (f x)) = _
    rw [List.destutter', List.head?_cons, Option.map_some]
    by_cases e : f x = f y
    · rw [ite_eq_right (fun h ↦ h e), e, ite_eq_left rfl]
      rfl
    · rw [ite_eq_left e, ite_eq_right (fun h ↦ e (Option.some.inj h).symm)]
      rfl

/-- Successive compressed projections are a single compressed projection. -/
theorem project_project [DecidableEq B] [DecidableEq C]
    (g : B → C) (f : A → B) (xs : List A) :
    project g (project f xs) = project (g ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [project_cons, project_cons, ← ih]
    generalize project f xs = ys
    by_cases h : ys.head? = some (f x)
    · rw [put, ite_eq_left h, put, ite_eq_left (by rw [project_head, h]; rfl)]
    · rw [put, ite_eq_right h, project_cons]
      rfl

variable [DecidableEq A] [DecidableEq B]

/-- Restriction retaining the A levels. -/
def left (xs : List (A ⊕ B)) := project Sum.getLeft? xs

/-- Restriction retaining the B levels. -/
def right (xs : List (A ⊕ B)) := project Sum.getRight? xs

/-- A visible letter represents side b, and a marker represents its opposite. -/
def trace (b : Bool) (xs : List (Option A)) :=
  project (fun a ↦ if a.isSome then b else !b) xs

theorem compatible (xs : List (A ⊕ B)) : trace true (left xs) = trace false (right xs) := by
  unfold trace left right
  rw [project_project, project_project]
  congr 1
  funext x
  cases x <;> rfl

omit [DecidableEq A] in
private theorem normal_cons {x : A} {xs : List A} :
    Normal (x :: xs) ↔ xs.head? ≠ some x ∧ Normal xs := by
  cases xs with
  | nil =>
    refine ⟨fun h ↦ ⟨by simp, h.tail⟩, fun _ ys e ↦ ?_⟩
    cases e with
    | cons _ h => cases h
  | cons y ys => rw [normal_cons_iff]; simp [ne_comm]

omit [DecidableEq A] in
/-- Projection followed by run compression produces a normal word. -/
theorem normal_project (f : A → B) (xs : List A) : Normal (project f xs) := by
  induction xs with
  | nil => intro ys h; cases h
  | cons x xs ih =>
    rw [project_cons, put]
    split
    · exact ih
    · exact normal_cons.mpr ⟨by assumption, ih⟩

omit [DecidableEq B] in
private theorem head_left (xs : List (A ⊕ B)) :
    (left xs).head? = xs.head?.map Sum.getLeft? := project_head _ _

omit [DecidableEq A] in
private theorem head_right (xs : List (A ⊕ B)) :
    (right xs).head? = xs.head?.map Sum.getRight? := project_head _ _

omit [DecidableEq B] in
private theorem left_ne (a : A) (xs : List (A ⊕ B)) :
    (left xs).head? ≠ some (some a) ↔ xs.head? ≠ some (.inl a) := by
  rw [head_left]
  cases xs.head? with
  | none => simp
  | some x => cases x <;> simp [Sum.getLeft?]

omit [DecidableEq A] in
private theorem right_ne (b : B) (xs : List (A ⊕ B)) :
    (right xs).head? ≠ some (some b) ↔ xs.head? ≠ some (.inr b) := by
  rw [head_right]
  cases xs.head? with
  | none => simp
  | some x => cases x <;> simp [Sum.getRight?]

private theorem inl_views {a : A} {xs : List (A ⊕ B)} (h : Normal (.inl a :: xs)) :
    left (.inl a :: xs) = some a :: left xs ∧
    right (.inl a :: xs) = put none (right xs) := by
  have ne := (left_ne a xs).mpr (normal_cons.mp h).1
  refine ⟨?_, project_cons _ _ _⟩
  exact (project_cons Sum.getLeft? (.inl a) xs).trans
    (show put (some a) (left xs) = _ from ite_eq_right ne)

private theorem inr_views {b : B} {xs : List (A ⊕ B)} (h : Normal (.inr b :: xs)) :
    left (.inr b :: xs) = put none (left xs) ∧
    right (.inr b :: xs) = some b :: right xs := by
  have ne := (right_ne b xs).mpr (normal_cons.mp h).1
  refine ⟨project_cons _ _ _, ?_⟩
  exact (project_cons Sum.getRight? (.inr b) xs).trans
    (show put (some b) (right xs) = _ from ite_eq_right ne)

private theorem put_inj {x y : List (Option A)}
    (same : x.head? = some none ↔ y.head? = some none)
    (h : put none x = put none y) : x = y := by
  unfold put at h
  by_cases e : x.head? = some none
  · rwa [ite_eq_left e, ite_eq_left (same.mp e)] at h
  · rw [ite_eq_right e, ite_eq_right (mt same.mpr e)] at h
    exact (List.cons.inj h).2

private theorem complementary (xs : List (A ⊕ B)) :
    (left xs).head? = some none ↔ ((right xs).head?.bind id).isSome := by
  rw [head_left, head_right]
  cases xs.head? with
  | none => simp
  | some x => cases x <;> simp [Sum.getLeft?, Sum.getRight?]

private theorem complementary' (xs : List (A ⊕ B)) :
    (right xs).head? = some none ↔ ((left xs).head?.bind id).isSome := by
  rw [head_left, head_right]
  cases xs.head? with
  | none => simp
  | some x => cases x <;> simp [Sum.getLeft?, Sum.getRight?]

/-- The two compressed views together determine any word without equal neighbours. -/
theorem ext {xs ys : List (A ⊕ B)} (hx : Normal xs) (hy : Normal ys)
    (l : left xs = left ys) (r : right xs = right ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have first := congrArg List.head? l
    rw [head_left, head_left] at first
    cases ys <;> simp_all
  | cons x xs ih =>
    have first := congrArg List.head? l
    rw [head_left, head_left] at first
    cases ys with
    | nil => simp at first
    | cons y ys =>
      cases x with
      | inl a =>
        cases y with
        | inr b => simp [Sum.getLeft?] at first
        | inl b =>
          rw [(inl_views hx).1, (inl_views hy).1] at l
          obtain ⟨e, el⟩ := List.cons.inj l
          obtain rfl := Option.some.inj e
          rw [(inl_views hx).2, (inl_views hy).2] at r
          have er := put_inj (by rw [complementary', complementary', el]) r
          exact congrArg (_ :: ·) (ih hx.tail hy.tail el er)
      | inr a =>
        cases y with
        | inl b => simp [Sum.getLeft?] at first
        | inr b =>
          rw [(inr_views hx).2, (inr_views hy).2] at r
          obtain ⟨e, er⟩ := List.cons.inj r
          obtain rfl := Option.some.inj e
          rw [(inr_views hx).1, (inr_views hy).1] at l
          have el := put_inj (by rw [complementary, complementary, er]) l
          exact congrArg (_ :: ·) (ih hx.tail hy.tail el er)

-- Consuming one visible letter removes the opposite marker only if
-- this ends its run. The recursive call consumes at least one letter.
omit [DecidableEq A] in
private theorem peel {x : A} {xs : List (Option A)} {ys : List (Option B)}
    (b : Bool) (hy : Normal (none :: ys))
    (e : trace b (some x :: xs) = trace (!b) (none :: ys)) :
    ∃ zs, Normal zs ∧ trace b xs = trace (!b) zs ∧
      put none zs = none :: ys ∧ zs.length ≤ ys.length + 1 := by
  have l : trace b (some x :: xs) = put b (trace b xs) := project_cons _ _ _
  rw [l] at e
  by_cases h : (trace b xs).head? = some b
  · refine ⟨none :: ys, hy, ?_, ?_, Nat.le_refl _⟩
    · rwa [put, ite_eq_left h] at e
    · simp [put]
  · have k : (trace (!b) ys).head? ≠ some b := by
      unfold trace
      rw [project_head]
      have ne := (normal_cons.mp hy).1
      cases ey : ys.head? with
      | none => simp
      | some y =>
        cases y with
        | none => exact (ne ey).elim
        | some z => cases b <;> simp
    have r : trace (!b) (none :: ys) = put b (trace (!b) ys) := by
      unfold trace
      rw [project_cons]
      simp
    rw [r, put, ite_eq_right h, put, ite_eq_right k] at e
    refine ⟨ys, hy.tail, (List.cons.inj e).2, ?_, Nat.le_succ _⟩
    exact ite_eq_right (normal_cons.mp hy).1

private theorem glue (xs : List (Option A)) (ys : List (Option B))
    (hx : Normal xs) (hy : Normal ys) (e : trace true xs = trace false ys) :
    ∃ w : List (A ⊕ B), Normal w ∧ left w = xs ∧ right w = ys := by
  have first := congrArg List.head? e
  unfold trace at first
  rw [project_head, project_head] at first
  match xs, ys with
  | [], [] => exact ⟨[], (fun _ h ↦ by cases h), rfl, rfl⟩
  | [], _ :: _ | _ :: _, [] | none :: _, none :: _ | some _ :: _, some _ :: _ =>
    simp at first
  | some a :: as, none :: bs =>
    obtain ⟨zs, hz, eq, ez, len⟩ := peel true hy e
    obtain ⟨w, hw, l, r⟩ := glue as zs hx.tail hz eq
    have hn : Normal (Sum.inl a :: w) := normal_cons.mpr
      ⟨(left_ne a w).mp (l.symm ▸ (normal_cons.mp hx).1), hw⟩
    obtain ⟨h₁, h₂⟩ := inl_views hn
    exact ⟨_, hn, h₁.trans (congrArg _ l), h₂.trans ((congrArg _ r).trans ez)⟩
  | none :: as, some b :: bs =>
    obtain ⟨zs, hz, eq, ez, len⟩ := peel false hx e.symm
    obtain ⟨w, hw, l, r⟩ := glue zs bs hz hy.tail eq.symm
    have hn : Normal (Sum.inr b :: w) := normal_cons.mpr
      ⟨(right_ne b w).mp (r.symm ▸ (normal_cons.mp hy).1), hw⟩
    obtain ⟨h₁, h₂⟩ := inr_views hn
    exact ⟨_, hn, h₁.trans ((congrArg _ l).trans ez), h₂.trans (congrArg _ r)⟩
termination_by xs.length + ys.length
decreasing_by all_goals simp only [List.length_cons]; omega

/-- Compatible compressed restrictions have a unique common normal word. -/
theorem existsUnique_iff (xs : List (Option A)) (ys : List (Option B))
    (hx : Normal xs) (hy : Normal ys) :
    (∃! w : List (A ⊕ B), Normal w ∧ left w = xs ∧ right w = ys) ↔
      trace true xs = trace false ys := by
  constructor
  · rintro ⟨w, ⟨_, rfl, rfl⟩, _⟩
    exact compatible w
  · intro e
    obtain ⟨w, hw, l, r⟩ := glue xs ys hx hy e
    exact ⟨w, ⟨hw, l, r⟩, fun _ h ↦
      ext h.1 hw (h.2.1.trans l.symm) (h.2.2.trans r.symm)⟩

end LeanFormalizations.WalkingAdjunction.Splice
