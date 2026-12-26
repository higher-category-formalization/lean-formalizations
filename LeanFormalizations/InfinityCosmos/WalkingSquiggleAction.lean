module

public import LeanFormalizations.InfinityCosmos.WalkingSquiggleCategory
public import LeanFormalizations.InfinityCosmos.WalkingIntervalRepresentation
public import LeanFormalizations.InfinityCosmos.WalkingPairReduction

/-!
# Simplicial operators on the arrows of the walking adjunction

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Definition 3.1.8. Pull back levels and delete matched pairs. A weak walk
records the direction at the end, inherited from the original strict arrow.
This prevents an empty result even when pairs at either end disappear.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace LeanFormalizations.WalkingAdjunction

open PairReduction Sign

variable {m n k : ℕ} {r s t : Sign} {x y : Fin (n + 2)}
  {xs ys : List (Fin (n + 2))}

private theorem twice (s : Sign) : flip (flip s) = s := by cases s <;> rfl

private def weak (s : Sign) (x y : Fin (n + 2)) : Prop :=
  match s with
  | minus => x ≤ y
  | plus => y ≤ x

private theorem weak_trans (h : weak s x y) {z : Fin (n + 2)} (h' : weak s y z) :
    weak s x z := by
  cases s
  · exact le_trans h h'
  · exact le_trans h' h

private theorem extreme (h : weak s x (level n s)) : x = level n s := by
  cases s
  · exact le_antisymm h (Fin.zero_le _)
  · exact le_antisymm (Fin.le_last _) h

private theorem first (h : weak (flip s) (level n s) x) : x = level n s := by
  apply extreme
  cases s <;> exact h

/-- Read a suffix after level x, retaining the signed right endpoint. -/
private def Walk (s : Sign) (x : Fin (n + 2)) (t : Sign) :
    List (Fin (n + 2)) → Prop
  | [] => x = level n t ∧ s = t
  | y :: ys => weak s x y ∧ Walk (flip s) y t ys

private theorem cancel (h : Walk s x t (y :: y :: xs)) : Walk s x t xs := by
  rw [Walk, Walk, twice] at h
  cases xs with
  | nil =>
    obtain ⟨hxy, _, hy, rfl⟩ := h
    rw [hy] at hxy
    exact ⟨extreme hxy, rfl⟩
  | cons z zs =>
    rw [Walk] at h
    exact ⟨weak_trans h.1 h.2.2.1, h.2.2.2⟩

private theorem step_walk (e : Step xs ys) (h : Walk s x t xs) : Walk s x t ys := by
  induction e generalizing s x with
  | cancel => exact cancel h
  | cons _ _ ih =>
    rw [Walk] at h
    exact ⟨h.1, ih h.2⟩

private theorem reduce_walk (h : Walk s x t xs) : Walk s x t (reduce xs) := by
  suffices ∀ zs, Relation.ReflTransGen Step xs zs → Walk s x t zs from
    this _ (steps_reduce xs)
  intro zs a
  induction a with
  | refl => exact h
  | tail _ b ih => exact step_walk b ih

private theorem strict_walk (h : Walk s x t xs) (hn : Normal (x :: xs)) :
    (x :: xs).getLast (by simp) = level n t ∧ Alternates s x xs := by
  induction xs generalizing x s with
  | nil => exact ⟨h.1, trivial⟩
  | cons y ys ih =>
    rw [Walk] at h
    obtain ⟨hne, hn'⟩ := (normal_cons_iff _ _ _).mp hn
    obtain ⟨hl, ha⟩ := ih h.2 hn'
    refine ⟨hl, ?_, ha⟩
    cases s
    · exact lt_of_le_of_ne h.1 hne
    · exact lt_of_le_of_ne h.1 (Ne.symm hne)

private theorem walk_word (h : Walk (flip s) (level n s) t xs) (hn : Normal xs) :
    ∃ a : Arrow n t s, a.word = xs := by
  cases xs with
  | nil =>
    rw [Walk] at h
    have e := level_injective n h.1
    have he : flip s = s := h.2.trans e.symm
    cases s <;> contradiction
  | cons x xs =>
    rw [Walk, twice] at h
    exact (Arrow.exists_word_iff t s _ _).mpr ⟨first h.1, strict_walk h.2 hn⟩

private theorem map_walk (f : Fin (n + 2) → Fin (m + 2)) (hf : Monotone f)
    (he : ∀ u, f (level n u) = level m u)
    (h : Alternates s x xs) (e : (x :: xs).getLast (by simp) = level n t)
    (p : phase s xs.length = t) : Walk s (f x) t (xs.map f) := by
  induction xs generalizing x s with
  | nil =>
    change x = level n t at e
    exact ⟨(congrArg f e).trans (he t), p⟩
  | cons y ys ih =>
    rw [Alternates] at h
    refine ⟨?_, ih h.2 e p⟩
    cases s
    · exact hf (le_of_lt h.1)
    · exact hf (le_of_lt h.1)

private theorem normal_word (h : Alternates s x xs) : Normal (x :: xs) := by
  induction xs generalizing x s with
  | nil =>
    intro ys e
    cases e with
    | cons _ h' => cases h'
  | cons y ys ih =>
    rw [Alternates] at h
    refine (normal_cons_iff _ _ _).mpr ⟨?_, ih h.2⟩
    cases s
    · exact ne_of_lt h.1
    · exact (ne_of_lt h.1).symm

namespace Arrow

theorem normal (a : Arrow n r s) : Normal a.word := normal_word a.strict

private theorem cut_level (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Sign) :
    Interval.cut f (level n s) = level m s := by
  cases s
  · exact (Interval.endpoints f).1
  · exact (Interval.endpoints f).2

/-- The signed direction inherited from the original arrow ensures that
reduction still produces an arrow with exactly the two given endpoints. -/
theorem exists_action (a : Arrow n r s) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ∃ b : Arrow m r s, b.word = reduce (a.word.map (Interval.cut f)) := by
  refine walk_word (reduce_walk ?_) (normal_reduce _)
  have h := map_walk _ (Interval.monotone_cut f) (cut_level f) a.strict a.last a.orientation
  rw [cut_level] at h
  rw [word, List.map_cons, cut_level, Walk, twice]
  exact ⟨by cases s <;> exact le_rfl, h⟩

/-- Right action from Definition 3.1.8. -/
noncomputable def act (a : Arrow n r s) (f : ⦋m⦌ ⟶ ⦋n⦌) : Arrow m r s :=
  (a.exists_action f).choose

theorem word_act (a : Arrow n r s) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (a.act f).word = reduce (a.word.map (Interval.cut f)) :=
  (a.exists_action f).choose_spec

theorem act_id (a : Arrow n r s) : a.act (𝟙 ⦋n⦌) = a := by
  apply word_injective
  have e : Interval.cut (𝟙 ⦋n⦌) = id :=
    funext fun i ↦ SimplexCategory.congr_toOrderHom_apply (Interval.action_id n) i
  rw [word_act, e, List.map_id, a.normal.reduce_eq]

theorem act_comp (a : Arrow n r s) (f : ⦋m⦌ ⟶ ⦋n⦌) (g : ⦋k⦌ ⟶ ⦋m⦌) :
    (a.act f).act g = a.act (g ≫ f) := by
  apply word_injective
  have e : Interval.cut (g ≫ f) = Interval.cut g ∘ Interval.cut f :=
    funext fun i ↦ SimplexCategory.congr_toOrderHom_apply (Interval.action_comp g f) i
  rw [word_act, word_act, word_act, substitution, e]

theorem identity_act (f : ⦋m⦌ ⟶ ⦋n⦌) (s : Sign) :
    (identity n s).act f = identity m s := by
  apply word_injective
  rw [word_act, word, List.map_cons, cut_level]
  rfl

private theorem reduce_left (xs ys : List (Fin (n + 2))) :
    reduce (reduce xs ++ ys) = reduce (xs ++ ys) := by
  suffices ∀ zs, Relation.ReflTransGen Step xs zs → reduce (zs ++ ys) = reduce (xs ++ ys) from
    this _ (steps_reduce xs)
  intro zs h
  induction h with
  | refl => rfl
  | tail _ e ih =>
    have a {u v : List (Fin (n + 2))} (b : Step u v) : Step (u ++ ys) (v ++ ys) := by
      induction b with
      | cancel => exact .cancel _ _
      | cons _ _ j => exact .cons _ j
    exact (a e).reduce_eq.symm.trans ih

private theorem reduce_right (xs ys : List (Fin (n + 2))) :
    reduce (xs ++ reduce ys) = reduce (xs ++ ys) := by
  induction xs with
  | nil => exact (normal_reduce ys).reduce_eq
  | cons x xs ih => exact congrArg (push x) ih

private theorem coalesce (a : Arrow n r s) (b : Arrow n s t)
    (u : Fin (n + 2) → Fin (m + 2)) :
    reduce ((a.comp b).word.map u) =
      reduce (b.word.map u ++ u (level n s) :: a.word.map u) := by
  have h : b.word.dropLast ++ [level n s] = b.word := by
    rw [← b.last]
    exact List.dropLast_append_getLast (List.cons_ne_nil _ _)
  rw [← h, word_comp, List.map_append, List.map_append, List.append_assoc]
  have e : Relation.ReflTransGen Step
      (b.word.dropLast.map u ++ u (level n s) :: u (level n s) :: a.word.map u)
      (b.word.dropLast.map u ++ a.word.map u) := by
    generalize b.word.dropLast.map u = l
    induction l with
    | nil => exact .single (.cancel _ _)
    | cons x xs ih => exact cons_steps x ih
  exact (reduce_eq_of_steps e).symm

/-- Insert a copy of the shared endpoint between the two full words.
It cancels with its neighbor and lets us reduce both factors independently. -/
theorem comp_act (a : Arrow n r s) (b : Arrow n s t) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (a.comp b).act f = (a.act f).comp (b.act f) := by
  apply word_injective
  have h := coalesce (a.act f) (b.act f) id
  simp only [List.map_id, id_eq, (Arrow.normal _).reduce_eq] at h
  rw [word_act, coalesce, cut_level, h, word_act, word_act, reduce_left]
  have e := reduce_right (b.word.map (Interval.cut f) ++ [level m s])
    (a.word.map (Interval.cut f))
  rw [List.append_assoc, List.append_assoc] at e
  exact e.symm

end Arrow

/-- The action of a simplex operator is a functor, fixing both signs. -/
@[expose] noncomputable def reindex (f : ⦋m⦌ ⟶ ⦋n⦌) : Stage n ⥤ Stage m where
  obj x := ⟨x.sign⟩
  map a := Arrow.act a f
  map_id x := Arrow.identity_act f x.sign
  map_comp a b := Arrow.comp_act a b f

end LeanFormalizations.WalkingAdjunction
