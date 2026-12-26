module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fin.Basic

/-!
# The categories of strictly undulating squiggles

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of
monads*, Definitions 3.1.2 and 3.1.3. In the written order the first
letter is the codomain. We store the remaining letters, so coalesced
concatenation is ordinary concatenation of tails in reverse arrow order.
-/

@[expose] public section

open CategoryTheory

namespace LeanFormalizations.WalkingAdjunction

/-- The two objects, also encoding the direction of the next turn. -/
inductive Sign
  | minus
  | plus
  deriving DecidableEq

open Sign

variable {n : ℕ}

/-- Bottom and top levels are distinct even in degree zero. -/
def level (n : ℕ) : Sign → Fin (n + 2)
  | minus => 0
  | plus => Fin.last (n + 1)

theorem level_injective (n : ℕ) : Function.Injective (level n) := by
  intro s t h
  cases s <;> cases t <;> simp [level] at *

def flip : Sign → Sign
  | minus => plus
  | plus => minus

/-- At minus turn up, at plus turn down. -/
def turn (s : Sign) (x y : Fin (n + 2)) : Prop :=
  match s with
  | minus => x < y
  | plus => y < x

/-- Alternate strict inequalities, starting in direction `s` at `x`. -/
def Alternates (s : Sign) (x : Fin (n + 2)) : List (Fin (n + 2)) → Prop
  | [] => True
  | y :: ys => turn s x y ∧ Alternates (flip s) y ys

/-- Direction after crossing a given number of adjacent pairs. -/
def phase (s : Sign) : ℕ → Sign
  | 0 => s
  | k + 1 => phase (flip s) k

variable {s t : Sign} {x y : Fin (n + 2)} {xs ys : List (Fin (n + 2))}

theorem turn_end (h : turn s x (level n t)) : flip s = t := by
  cases s <;> cases t <;> simp [turn, level, flip] at *
  exact Nat.not_lt.mpr (Fin.le_last x) h

theorem Alternates.orientation (h : Alternates s x xs)
    (start : x = level n t → s = t)
    (stop : (x :: xs).getLast (by simp) = level n t) : phase s xs.length = t := by
  induction xs generalizing s x with
  | nil => exact start stop
  | cons y ys ih =>
    rw [Alternates] at h
    exact ih h.2 (fun e ↦ turn_end (e ▸ h.1)) stop

theorem Alternates.append (h : Alternates s x xs)
    (k : Alternates (phase s xs.length) ((x :: xs).getLast (by simp)) ys) :
    Alternates s x (xs ++ ys) := by
  induction xs generalizing s x with
  | nil => exact k
  | cons y xs ih =>
    rw [Alternates] at h
    rw [List.cons_append, Alternates]
    exact ⟨h.1, ih h.2 k⟩

private theorem last_append (a : Fin (n + 2)) (as bs : List (Fin (n + 2))) :
    (a :: (as ++ bs)).getLast (by simp) =
    ((a :: as).getLast (by simp) :: bs).getLast (by simp) := by
  induction as generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih x

/-- An n-arrow with its domain on the right. The left endpoint is stored
implicitly. No parity or final direction is assumed. -/
@[ext]
structure Arrow (n : ℕ) (src tgt : Sign) where
  tail : List (Fin (n + 2))
  strict : Alternates tgt (level n tgt) tail
  last : (level n tgt :: tail).getLast (by simp) = level n src

namespace Arrow

variable {r u : Sign}

/-- The full nonempty string, read from codomain to domain. -/
def word (a : Arrow n s t) : List (Fin (n + 2)) := level n t :: a.tail

def width (a : Arrow n s t) : ℕ := a.tail.length

theorem width_eq (a : Arrow n s t) : a.width = a.word.length - 1 := rfl

theorem orientation (a : Arrow n s t) : phase t a.width = s :=
  a.strict.orientation (fun e ↦ level_injective n e) a.last

/-- The singleton identity. -/
def identity (n : ℕ) (s : Sign) : Arrow n s s :=
  ⟨[], trivial, rfl⟩

/-- Write b first and then append all but the first letter of a. -/
def comp (a : Arrow n r s) (b : Arrow n s t) : Arrow n r t where
  tail := b.tail ++ a.tail
  strict := b.strict.append (by
    rw [b.last, show phase t b.tail.length = s from b.orientation]
    exact a.strict)
  last := by
    rw [last_append, b.last]
    exact a.last

/-- The coalesced concatenation in the order of Definition 3.1.3. -/
theorem word_comp (a : Arrow n r s) (b : Arrow n s t) :
    (a.comp b).word = b.word.dropLast ++ a.word := by
  have h : b.word.dropLast ++ [level n s] = b.word := by
    rw [← b.last]
    exact List.dropLast_append_getLast (List.cons_ne_nil _ _)
  change b.word ++ a.tail = b.word.dropLast ++ (level n s :: a.tail)
  exact (congrArg (· ++ a.tail) h).symm.trans (List.append_assoc _ _ _)

theorem width_comp (a : Arrow n r s) (b : Arrow n s t) :
    (a.comp b).width = b.width + a.width := List.length_append

theorem word_injective : Function.Injective (word (n := n) (s := s) (t := t)) := by
  intro a b h
  exact Arrow.ext (List.cons.inj h).2

/-- Exact recognition of written strings with prescribed endpoints. -/
theorem exists_word_iff (s t : Sign) (x : Fin (n + 2)) (xs : List (Fin (n + 2))) :
    (∃ a : Arrow n s t, a.word = x :: xs) ↔
    x = level n t ∧ (x :: xs).getLast (by simp) = level n s ∧ Alternates t x xs := by
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨rfl, a.last, a.strict⟩
  · rintro ⟨rfl, e, h⟩
    exact ⟨⟨xs, h, e⟩, rfl⟩

theorem id_comp (a : Arrow n s t) : (identity n s).comp a = a :=
  Arrow.ext (List.append_nil _)

theorem comp_id (a : Arrow n s t) : a.comp (identity n t) = a := rfl

theorem assoc (a : Arrow n r s) (b : Arrow n s t) (c : Arrow n t u) :
    (a.comp b).comp c = a.comp (b.comp c) :=
  Arrow.ext (List.append_assoc _ _ _).symm

end Arrow

/-- The two signs as objects of the category in degree n. -/
structure Stage (n : ℕ) where
  sign : Sign

instance stageCategory : SmallCategory (Stage n) where
  Hom x y := Arrow n x.sign y.sign
  id x := Arrow.identity n x.sign
  comp a b := Arrow.comp a b
  id_comp := Arrow.id_comp
  comp_id := Arrow.comp_id
  assoc := Arrow.assoc

end LeanFormalizations.WalkingAdjunction
