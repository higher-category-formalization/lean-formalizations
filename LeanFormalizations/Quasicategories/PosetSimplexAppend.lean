module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Appending an upper-bound block in a poset nerve

A simplex whose vertices lie below an element of a poset extends across an
ordinal sum by adjoining a constant block at that element. This is the
simplex-level construction for cones in the converse of HTT Example 5.3.1.8.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

variable {P : Type u} [PartialOrder P]

/-- Extend a poset simplex to an ordinal sum by making the second block
constant at an upper bound of the vertices in the first block. -/
def appendUpperBound {p : SimplexCategory} (q : SimplexCategory)
    (f : ComposableArrows P p.len) (b : P) (hb : ∀ i, f.obj i ≤ b) :
    ComposableArrows P (tensorObjOf p q).len := by
  let vertices : Fin ((p.len + 1) + (q.len + 1)) → P := Fin.addCases f.obj (fun _ ↦ b)
  have hv : Monotone vertices := by
    intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · simp only [vertices, Fin.addCases_left]
      exact leOfHom (f.map (homOfLE (by simpa only [Fin.le_def, Fin.val_castAdd] using hij)))
    · simpa only [vertices, Fin.addCases_left, Fin.addCases_right] using hb _
    · exfalso
      simp only [Fin.le_def, Fin.val_natAdd, Fin.val_castAdd] at hij
      omega
    · simp only [vertices, Fin.addCases_right, le_refl]
  exact (hv.comp (Fin.castOrderIso (Nat.succ_add p.len (q.len + 1)).symm).monotone).functor

/-- Restriction to the first block recovers the original simplex. -/
theorem nerve_map_inl'_appendUpperBound {p q : SimplexCategory}
    (f : ComposableArrows P p.len) (b : P) (hb : ∀ i, f.obj i ≤ b) :
    (nerve P).map (inl' p q).op (appendUpperBound q f b hb) = f := by
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change (appendUpperBound q f b hb).obj ((inl' p q).toOrderHom i) = f.obj i
  rw [inl'_eval]
  simp [appendUpperBound, Fin.cast_cast]

/-- Restriction to the second block is the constant simplex at the upper bound. -/
theorem nerve_map_inr'_appendUpperBound {p q : SimplexCategory}
    (f : ComposableArrows P p.len) (b : P) (hb : ∀ i, f.obj i ≤ b) :
    (nerve P).map (inr' p q).op (appendUpperBound q f b hb) =
      (Functor.const (Fin (q.len + 1))).obj b := by
  refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  change (appendUpperBound q f b hb).obj ((inr' p q).toOrderHom i) = b
  rw [inr'_eval]
  simp [appendUpperBound, Fin.cast_cast]

example : ∃ e : ComposableArrows (Fin 2) 1, e.obj 0 = 0 ∧ e.obj 1 = 1 := by
  let f := ComposableArrows.mk₀ (0 : Fin 2)
  exact ⟨appendUpperBound ⦋0⦌ f 1 (fun _ ↦ by change (0 : Fin 2) ≤ 1; decide), rfl, rfl⟩

end LeanFormalizations.Quasicategories
