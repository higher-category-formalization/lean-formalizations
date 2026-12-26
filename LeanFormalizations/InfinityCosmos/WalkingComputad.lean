module

public import LeanFormalizations.InfinityCosmos.EnrichedWalkingAdjunction
public import LeanFormalizations.InfinityCosmos.WalkingAtomicCuts
public import LeanFormalizations.InfinityCosmos.WalkingDegeneracyImage
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

/-!
# The walking adjunction is a simplicial computad

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Proposition 3.1.10, in the two explicit clauses of Observation 2.1.5.
A path is read in composition order. In the word for its composite the last
edge occurs first, ending at the first sign after the initial letter.
-/

@[expose] public section

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction

variable {n m : ℕ}

/-- Vertices of the quiver of atomic arrows in degree n. -/
structure Vertex (n : ℕ) where
  sign : Sign

instance atomicQuiver : Quiver (Vertex n) where
  Hom x y := {a : Arrow n x.sign y.sign // a.Atomic}

namespace Vertex

variable {x y z : Vertex n}

/-- Evaluate a path by composition in the given degree of Adj. -/
def eval {x : Vertex n} : {y : Vertex n} → Quiver.Path x y → Arrow n x.sign y.sign
  | _, .nil => Arrow.identity n x.sign
  | _, .cons p e => (eval p).comp e.val

theorem eval_comp (p : Quiver.Path x y) (q : Quiver.Path y z) :
    eval (p.comp q) = (eval p).comp (eval q) := by
  induction q with
  | nil => rfl
  | cons q e ih => rw [Quiver.Path.comp_cons, eval, eval, ih, Arrow.assoc]

private theorem tail_atom {s t : Sign} (a : Arrow n s t) (h : a.Atomic) :
    a.tail = a.interior ++ [level n s] := by
  have ne := mt a.isIdentity_iff.mpr h.1
  have last := a.last
  rw [List.getLast_cons ne] at last
  exact (last ▸ List.dropLast_append_getLast ne).symm

private theorem first_sign {xs ys as bs : List (Fin (n + 2))} {r s : Sign}
    (hx : ∀ t, level n t ∉ xs) (hy : ∀ t, level n t ∉ ys)
    (h : xs ++ level n r :: as = ys ++ level n s :: bs) :
    r = s ∧ xs = ys ∧ as = bs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      obtain ⟨e, f⟩ := List.cons.inj h
      exact ⟨level_injective n e, rfl, f⟩
    | cons b ys =>
      exact False.elim (hy r (List.mem_cons.mpr (.inl (List.cons.inj h).1)))
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (hx s (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm)))
    | cons b ys =>
      obtain ⟨rfl, e⟩ := List.cons.inj h
      obtain ⟨rs, eq, f⟩ := ih (fun t m ↦ hx t (List.mem_cons_of_mem _ m))
        (fun t m ↦ hy t (List.mem_cons_of_mem _ m)) e
      exact ⟨rs, congrArg (List.cons a) eq, f⟩

private theorem eval_tail (p : Quiver.Path x y) (e : y ⟶ z) :
    (eval (p.cons e)).tail = e.val.interior ++ level n y.sign :: (eval p).tail := by
  change e.val.tail ++ (eval p).tail = _
  rw [tail_atom e.val e.property, List.append_assoc]
  rfl

theorem eval_injective : Function.Injective (eval (x := x) (y := y)) := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons q e =>
      have t := congrArg Arrow.tail h
      rw [eval_tail] at t
      simp [eval, Arrow.identity] at t
  | @cons y z p e ih =>
    intro q h
    have t := congrArg Arrow.tail h
    rw [eval_tail] at t
    cases q with
    | nil => simp [eval, Arrow.identity] at t
    | @cons w _ q f =>
      rw [eval_tail] at t
      obtain ⟨s, eq, rest⟩ := first_sign ((e.val.atomic_iff.mp e.property).2)
        ((f.val.atomic_iff.mp f.property).2) t
      have a : y = w := congrArg Vertex.mk s
      subst w
      have b : e = f := Subtype.ext (Arrow.ext (by
        rw [tail_atom e.val e.property, tail_atom f.val f.property, eq]))
      exact congrArg₂ Quiver.Path.cons (ih (Arrow.ext rest)) b

private theorem positive {s t : Sign} {a : Arrow n s t} (h : ¬ a.IsIdentity) :
    0 < a.width := List.length_pos_of_ne_nil (mt a.isIdentity_iff.mpr h)

private theorem factor {s t : Sign} (a : Arrow n s t) :
    ∃ p : Quiver.Path (mk s : Vertex n) (mk t), eval p = a := by
  by_cases h : a.IsIdentity
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨.nil, rfl⟩
  by_cases k : ∀ r, level n r ∉ a.interior
  · exact ⟨.cons .nil ⟨a, a.atomic_iff.mpr ⟨h, k⟩⟩, a.id_comp⟩
  push Not at k
  obtain ⟨r, hr⟩ := k
  obtain ⟨b, c, eq, hb, hc⟩ := (a.factors_iff r).mpr hr
  have w : a.width = c.width + b.width := eq ▸ b.width_comp c
  have pb := positive hb
  have pc := positive hc
  obtain ⟨p, hp⟩ := factor b
  obtain ⟨q, hq⟩ := factor c
  exact ⟨p.comp q, by rw [eval_comp, hp, hq, eq]⟩
termination_by a.width
decreasing_by all_goals omega

/-- The free category on the atomic quiver has exactly the given homs. -/
theorem eval_bijective : Function.Bijective (eval (x := x) (y := y)) :=
  ⟨eval_injective, fun a ↦ factor a⟩

end Vertex

namespace Arrow

variable {s t : Sign}

theorem Atomic.sigma {a : Arrow n s t} (ha : a.Atomic) (i : Fin (n + 1)) :
    (a.act (σ i)).Atomic := by
  have e : (a.act (σ i)).tail = a.tail.map i.castSucc.succ.succAbove :=
    (List.cons.inj (a.word_sigma i)).2
  refine (atomic_iff _).mpr ⟨fun h ↦ ha.1 (a.isIdentity_iff.mpr ?_), ?_⟩
  · simpa [e] using (isIdentity_iff _).mp h
  · intro r
    have eq : i.castSucc.succ.succAbove (level n r) = level (n + 1) r := by
      have p := ((identity n r).sign_sigma i r 0).mpr rfl
      rw [word_sigma] at p
      exact Option.some.inj p
    rw [interior, e, ← List.map_dropLast, ← eq]
    simpa only [interior, List.mem_map, Fin.succAbove_right_inj, exists_eq_right] using
      (a.atomic_iff.mp ha).2 r

/-- Every degeneracy operator preserves atomicity. -/
theorem Atomic.act {a : Arrow n s t} (ha : a.Atomic) (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f] :
    (a.act f).Atomic := by
  let P : MorphismProperty SimplexCategory := fun x y g ↦
    ∀ b : Arrow y.len s t, b.Atomic → (b.act g).Atomic
  suffices h : P f from h a ha
  apply SimplexCategory.epi_induction (motive := P) _ _ f
  · intro x b hb
    rwa [act_id]
  · intro x y g i ih b hb
    rw [← act_comp]
    exact (ih b hb).sigma i

end Arrow

/-- Riehl–Verity 3.1.10, using the explicit characterization in 2.1.5.
The empty path represents an identity. The maps `arrows_id`, `arrows_comp`
and `arrows_map` identify these operations with the enriched ones. -/
theorem adj_computad (s t : Adj.{u}) (n : ℕ) :
    (∀ a : (s ⟶[SSet.{u}] t) _⦋n⦌,
      ∃! p : Quiver.Path (Vertex.mk (objects s) : Vertex n) (Vertex.mk (objects t)),
        Vertex.eval p = arrows s t n a) ∧
    (∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) [Epi f] (a : (s ⟶[SSet.{u}] t) _⦋n⦌),
      (arrows s t n a).Atomic →
        (arrows s t m ((s ⟶[SSet.{u}] t).map f.op a)).Atomic) := by
  constructor
  · intro a
    obtain ⟨p, h⟩ := (Vertex.eval_bijective (x := ⟨objects s⟩) (y := ⟨objects t⟩)).2
      (arrows s t n a)
    exact ⟨p, h, fun q e ↦ Vertex.eval_injective (e.trans h.symm)⟩
  · intro m f _ a ha
    rw [arrows_map]
    exact ha.act f

end LeanFormalizations.WalkingAdjunction
