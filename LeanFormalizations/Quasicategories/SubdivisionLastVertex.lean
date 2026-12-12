module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.Data.Finset.Max

/-!
# The last vertex before collapsing the subdivision

In [HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L261-L283)
the nerve K of the nonempty subsets of an ordinal is Mathlib's
`SimplexCategory.sd` on that ordinal. The
[map inducing the projection](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L309)
takes each subset to its greatest element.

This map is constant on each elementary identification in the description
of Q. The identification of the resulting quotient with the coherent Hom
of the collapsed cone remains a separate step.
-/

@[expose] public section

open CategoryTheory Opposite PartialOrder SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- The greatest element of a nonempty finite subset, ordered by inclusion. -/
def subdivisionMaximum (n : ℕ) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) →o ULift.{u} (Fin (n + 1)) where
  toFun s := s.finset.max' s.nonempty
  monotone' _ _ h := Finset.max'_subset _ h

/-- The nerve of the maximum map is natural for all simplex operators,
including those that identify vertices. -/
def subdivisionLastVertex : SimplexCategory.sd.{u} ⟶ SSet.stdSimplex.{u} where
  app n := nerveMap (subdivisionMaximum n.len).monotone.functor ≫
    (stdSimplex.isoNerve n.len).inv
  naturality := by
    rintro ⟨n⟩ ⟨m⟩ f
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro j
    let s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.obj j
    let g : ULift.{u} (Fin (n + 1)) →o ULift.{u} (Fin (m + 1)) := f.toOrderHom.uliftMap
    change ((s.map g).finset.max' (s.map g).nonempty).down =
      (g (s.finset.max' s.nonempty)).down
    rw [g.monotone.map_finset_max' s.nonempty]
    congr 2
    ext k
    -- Chain images use classical equality, whereas the maximum lemma uses the linear order.
    let : DecidableEq (ULift.{u} (Fin (m + 1))) := LinearOrder.toDecidableEq
    rw [NonemptyFiniteChains.mem_map_iff, Finset.mem_image]

variable {n d : ℕ}

/-- The last-vertex map reads off the maximum at each vertex of the chain. -/
theorem subdivisionLastVertex_apply (x : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌)
    (j : Fin (d + 1)) :
    (subdivisionLastVertex.app ⦋n⦌).app (op ⦋d⦌) x j =
      (Finset.max' (α := ULift.{u} (Fin (n + 1))) (x.obj j).finset (x.obj j).nonempty).down := rfl

/-- In the face with coordinate i equal to one, the elementary collapse
forgets exactly the coordinates strictly below i. The same i must work
for the entire simplex. -/
def SubdivisionCollapse (i : Fin (n + 1)) (x y : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌) : Prop :=
  ∀ j : Fin (d + 1), ULift.up i ∈ (x.obj j).finset ∧ ULift.up i ∈ (y.obj j).finset ∧
    ∀ k : Fin (n + 1), i < k → (ULift.up k ∈ (x.obj j).finset ↔ ULift.up k ∈ (y.obj j).finset)

variable {i : Fin (n + 1)} {x y : (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋d⦌}

/-- Restricting the chain along a simplicial operator keeps its common coordinate. -/
theorem SubdivisionCollapse.restrict (h : SubdivisionCollapse i x y) {e : ℕ}
    (g : ⦋e⦌ ⟶ ⦋d⦌) :
    SubdivisionCollapse i ((SimplexCategory.sd.obj ⦋n⦌).map g.op x)
      ((SimplexCategory.sd.obj ⦋n⦌).map g.op y) :=
  fun j ↦ h (g.toOrderHom j)

private theorem tail_mem_image {m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    {s t : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))}
    (h : ∀ k : Fin (n + 1), i < k → ULift.up k ∈ s.finset → ULift.up k ∈ t.finset)
    {l : Fin (m + 1)} (hl : f.toOrderHom i < l)
    (hs : ULift.up.{u} l ∈ (s.map f.toOrderHom.uliftMap).finset) :
    ULift.up.{u} l ∈ (t.map f.toOrderHom.uliftMap).finset := by
  obtain ⟨⟨k⟩, hk, e⟩ := (NonemptyFiniteChains.mem_map_iff _ _ _).mp hs
  refine (NonemptyFiniteChains.mem_map_iff _ _ _).mpr ⟨ULift.up k, h k ?_ hk, e⟩
  by_contra! hki
  have w : f.toOrderHom k = l := congrArg ULift.down e
  exact hl.not_ge (w ▸ f.toOrderHom.monotone hki)

/-- Direct image takes the elementary collapse at i to the one at f(i).
Every preimage of a vertex strictly above f(i) is strictly above i, even
when f has repetitions. -/
theorem SubdivisionCollapse.map (h : SubdivisionCollapse i x y) {m : ℕ}
    (f : ⦋n⦌ ⟶ ⦋m⦌) :
    SubdivisionCollapse (f.toOrderHom i) ((SimplexCategory.sd.map f).app (op ⦋d⦌) x)
      ((SimplexCategory.sd.map f).app (op ⦋d⦌) y) := by
  intro j
  obtain ⟨hx, hy, hxy⟩ := h j
  let s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := x.obj j
  let t : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) := y.obj j
  let g : ULift.{u} (Fin (n + 1)) →o ULift.{u} (Fin (m + 1)) := f.toOrderHom.uliftMap
  refine ⟨(s.mem_map_iff g _).mpr ⟨ULift.up i, hx, rfl⟩,
    (t.mem_map_iff g _).mpr ⟨ULift.up i, hy, rfl⟩, ?_⟩
  intro l hl
  exact ⟨tail_mem_image f (s := s) (t := t) (fun k hk ↦ (hxy k hk).mp) hl,
    tail_mem_image f (s := t) (t := s) (fun k hk ↦ (hxy k hk).mpr) hl⟩

private theorem maximum_le_of_tail {s t : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))}
    (ht : ULift.up i ∈ t.finset)
    (h : ∀ k : Fin (n + 1), i < k → ULift.up k ∈ s.finset → ULift.up k ∈ t.finset) :
    s.finset.max' s.nonempty ≤ t.finset.max' t.nonempty := by
  rcases le_or_gt (s.finset.max' s.nonempty).down i with hle | hgt
  · exact le_trans (show s.finset.max' s.nonempty ≤ ULift.up i from hle)
      (t.finset.le_max' _ ht)
  · exact t.finset.le_max' _ (h _ hgt (s.finset.max'_mem s.nonempty))

/-- The last-vertex map agrees on the two simplices of every elementary
collapse, before forming the quotient. -/
theorem SubdivisionCollapse.lastVertex_eq (h : SubdivisionCollapse i x y) :
    (subdivisionLastVertex.app ⦋n⦌).app (op ⦋d⦌) x =
      (subdivisionLastVertex.app ⦋n⦌).app (op ⦋d⦌) y := by
  apply stdSimplex.ext
  intro j
  obtain ⟨hx, hy, hxy⟩ := h j
  rw [subdivisionLastVertex_apply, subdivisionLastVertex_apply]
  exact congrArg ULift.down (le_antisymm
    (maximum_le_of_tail (s := x.obj j) (t := y.obj j) hy (fun k hk ↦ (hxy k hk).mp))
    (maximum_le_of_tail (s := y.obj j) (t := x.obj j) hx (fun k hk ↦ (hxy k hk).mpr)))

end

end LeanFormalizations.Quasicategories
