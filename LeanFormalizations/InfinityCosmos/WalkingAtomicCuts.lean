module

public import LeanFormalizations.InfinityCosmos.WalkingSquiggleCategory

/-!
# Cutting a squiggle at an interior sign

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Observations 2.1.5 and 3.1.4. Each marked occurrence gives a unique pair
of factors with that cut position. Only nonidentities can be atomic.
-/

@[expose] public section

namespace LeanFormalizations.WalkingAdjunction

variable {n : ℕ} {r s t : Sign}

private theorem split_strict {x : Fin (n + 2)} {xs ys : List (Fin (n + 2))}
    (h : Alternates t x (xs ++ level n r :: ys)) :
    Alternates t x (xs ++ [level n r]) ∧ Alternates r (level n r) ys := by
  induction xs generalizing x t with
  | nil =>
    rw [List.nil_append, Alternates] at h
    exact ⟨⟨h.1, trivial⟩, turn_end h.1 ▸ h.2⟩
  | cons z xs ih =>
    rw [List.cons_append, Alternates] at h
    obtain ⟨left, right⟩ := ih h.2
    exact ⟨⟨h.1, left⟩, right⟩

namespace Arrow

/-- A singleton identity, allowing the endpoints to differ in the type. -/
def IsIdentity (a : Arrow n s t) : Prop :=
  ∃ e : s = t, a = (e.symm ▸ identity n t : Arrow n s t)

/-- Exactly the letters strictly between the codomain and the domain. -/
def interior (a : Arrow n s t) := a.tail.dropLast

/-- Nonidentity and indecomposable under the actual degreewise composition. -/
def Atomic (a : Arrow n s t) : Prop :=
  ¬ a.IsIdentity ∧ ∀ {r : Sign} (b : Arrow n s r) (c : Arrow n r t),
    b.comp c = a → b.IsIdentity ∨ c.IsIdentity

theorem isIdentity_iff (a : Arrow n s t) : a.IsIdentity ↔ a.tail = [] := by
  constructor
  · rintro ⟨rfl, rfl⟩
    rfl
  · intro h
    have e := a.last
    rw [h] at e
    have eq : t = s := level_injective n e
    subst t
    exact ⟨rfl, Arrow.ext h⟩

private theorem tail_eq (a : Arrow n s t) (ha : ¬ a.IsIdentity) :
    a.tail = a.interior ++ [level n s] := by
  have ne := mt a.isIdentity_iff.mpr ha
  have last := a.last
  rw [List.getLast_cons ne] at last
  exact (last ▸ List.dropLast_append_getLast ne).symm

/-- The factors at a marked occurrence. The second factor is written first.
Fixing its width fixes the cut, even when the same sign occurs repeatedly. -/
theorem split_at (a : Arrow n s t) {xs ys : List (Fin (n + 2))}
    (h : a.interior = xs ++ level n r :: ys) :
    ∃! p : Arrow n s r × Arrow n r t, p.1.comp p.2 = a ∧
      ¬ p.1.IsIdentity ∧ ¬ p.2.IsIdentity ∧ p.2.width = xs.length + 1 := by
  have ha : ¬ a.IsIdentity := by
    intro e
    simp [interior, a.isIdentity_iff.mp e] at h
  have cut := a.tail_eq ha
  rw [h, List.append_assoc, List.cons_append] at cut
  have strict := a.strict
  rw [cut] at strict
  obtain ⟨left, right⟩ := split_strict strict
  let b : Arrow n s r := ⟨ys ++ [level n s], right,
    List.getLast_append_singleton (level n r :: ys)⟩
  let c : Arrow n r t := ⟨xs ++ [level n r], left,
    List.getLast_append_singleton (level n t :: xs)⟩
  have eq : b.comp c = a := Arrow.ext (by
    change (xs ++ [level n r]) ++ (ys ++ [level n s]) = a.tail
    rw [List.append_assoc, cut]
    rfl)
  have wc : c.width = xs.length + 1 := by simp [width, c]
  refine ⟨(b, c), ⟨eq, ?_, ?_, wc⟩, ?_⟩
  · simp [isIdentity_iff, b]
  · simp [isIdentity_iff, c]
  · rintro ⟨d, e⟩ ⟨de, _, _, we⟩
    have same : e.tail ++ d.tail = c.tail ++ b.tail :=
      congrArg tail (de.trans eq.symm)
    obtain ⟨ec, db⟩ := List.append_inj same (we.trans wc.symm)
    exact Prod.ext (Arrow.ext db) (Arrow.ext ec)

/-- Read the cut letter and the two pieces back off any nontrivial composite. -/
theorem interior_comp {b : Arrow n s r} {c : Arrow n r t}
    (hb : ¬ b.IsIdentity) (hc : ¬ c.IsIdentity) :
    (b.comp c).interior = c.interior ++ level n r :: b.interior := by
  change (c.tail ++ b.tail).dropLast = _
  rw [List.dropLast_append_of_ne_nil (mt b.isIdentity_iff.mpr hb), c.tail_eq hc,
    List.append_assoc]
  rfl

/-- Exact recognition of the intermediate object of a nontrivial factorization. -/
theorem factors_iff (a : Arrow n s t) (r : Sign) :
    (∃ (b : Arrow n s r) (c : Arrow n r t), b.comp c = a ∧
      ¬ b.IsIdentity ∧ ¬ c.IsIdentity) ↔ level n r ∈ a.interior := by
  constructor
  · rintro ⟨b, c, rfl, hb, hc⟩
    simp [interior_comp hb hc]
  · intro h
    obtain ⟨xs, ys, eq⟩ := List.mem_iff_append.mp h
    obtain ⟨⟨b, c⟩, ⟨e, hb, hc, _⟩, _⟩ := a.split_at eq
    exact ⟨b, c, e, hb, hc⟩

theorem atomic_iff (a : Arrow n s t) :
    a.Atomic ↔ ¬ a.IsIdentity ∧ ∀ r, level n r ∉ a.interior := by
  constructor
  · rintro ⟨ha, k⟩
    refine ⟨ha, fun r h ↦ ?_⟩
    obtain ⟨b, c, e, hb, hc⟩ := (a.factors_iff r).mpr h
    exact (k b c e).elim hb hc
  · rintro ⟨ha, k⟩
    refine ⟨ha, fun {r} b c e ↦ ?_⟩
    by_cases hb : b.IsIdentity
    · exact Or.inl hb
    · exact Or.inr (Classical.byContradiction fun hc ↦
        k r ((a.factors_iff r).mp ⟨b, c, e, hb, hc⟩))

end Arrow

end LeanFormalizations.WalkingAdjunction
