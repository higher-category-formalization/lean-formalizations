module

public import LeanFormalizations.Quasicategories.WalkingIdempotent
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Extending simplices of the walking idempotent across a cone block

On an ordinal sum, keep the given simplex in the left block and make the
right block constant. Every arrow from left to right maps to the absorbing
endomorphism. This is the nonempty-block case of the cone map from HTT
Lemma 4.4.5.9.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

private def appendArrow {a n : ℕ} (f : Fin a ⥤ WalkingIdempotent.{u})
    (i j : Fin n) (hij : i ≤ j) : ULift.{u} WalkingIdempotentEnd :=
  if hj : j.val < a then
    f.map (homOfLE (show i.castLT (lt_of_le_of_lt hij hj) ≤ j.castLT hj from hij))
  else if i.val < a then ⟨.idempotent⟩ else 1

private def appendFunctor {a n : ℕ} (f : Fin a ⥤ WalkingIdempotent.{u}) :
    Fin n ⥤ WalkingIdempotent.{u} where
  obj _ := SingleObj.star _
  map {i j} h := appendArrow f i j (leOfHom h)
  map_id i := by
    by_cases hi : i.val < a
    · simp only [appendArrow, dite_eq_left hi, homOfLE_refl]
      exact f.map_id _
    · simp [appendArrow, hi, SingleObj.id_as_one]
  map_comp {i j k} hij hjk := by
    change appendArrow f i k (leOfHom (hij ≫ hjk)) =
      appendArrow f j k (leOfHom hjk) * appendArrow f i j (leOfHom hij)
    by_cases hk : k.val < a
    · have hj : j.val < a := lt_of_le_of_lt (leOfHom hjk) hk
      simp only [appendArrow, dite_eq_left hk, dite_eq_left hj]
      rw [← SingleObj.comp_as_mul, ← Functor.map_comp]
      congr 1
    · by_cases hj : j.val < a
      · have hi : i.val < a := lt_of_le_of_lt (leOfHom hij) hj
        simp only [appendArrow, dite_eq_right hk, dite_eq_left hj, ite_eq_left hi, ite_eq_left hj]
        rfl
      · by_cases hi : i.val < a <;> simp [appendArrow, hk, hj, hi]

/-- Extend a simplex of `Idem` by a constant right block, sending all arrows
across the blocks to the absorbing idempotent. -/
def appendIdempotentBlock {p : SimplexCategory} (q : SimplexCategory)
    (f : ComposableArrows WalkingIdempotent.{u} p.len) :
    ComposableArrows WalkingIdempotent.{u} (tensorObjOf p q).len :=
  appendFunctor f

private theorem idemHomTransport {x y x' y' : WalkingIdempotent.{u}}
    (hx : x = x') (hy : y = y') (f : x' ⟶ y') :
    (show ULift.{u} WalkingIdempotentEnd from eqToHom hx ≫ f ≫ eqToHom hy.symm) =
      (show ULift.{u} WalkingIdempotentEnd from f) := by
  cases hx
  cases hy
  simp

private theorem idemMap_eq_of_indices {a : ℕ} (f : Fin a ⥤ WalkingIdempotent.{u})
    {i j i' j' : Fin a} (hi : i = i') (hj : j = j') (h : i ≤ j) (h' : i' ≤ j') :
    (show ULift.{u} WalkingIdempotentEnd from f.map (homOfLE h)) =
      (show ULift.{u} WalkingIdempotentEnd from f.map (homOfLE h')) := by
  subst i'
  subst j'
  rfl

/-- Restricting to the left block recovers the given simplex. -/
theorem nerve_map_inl'_appendIdempotentBlock {p q : SimplexCategory}
    (f : ComposableArrows WalkingIdempotent.{u} p.len) :
    Idem.map (inl' p q).op (appendIdempotentBlock q f) = f := by
  refine ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro i hi
  change i < p.len at hi
  refine Eq.trans ?_ (idemHomTransport (Subsingleton.elim _ _) (Subsingleton.elim _ _) _).symm
  change appendArrow f ((inl' p q).toOrderHom ⟨i, by omega⟩)
    ((inl' p q).toOrderHom ⟨i + 1, by omega⟩)
    ((inl' p q).toOrderHom.monotone (Fin.mk_le_mk.2 (Nat.le_succ i))) = f.map' i (i + 1)
  simp only [appendArrow, inl'_eval, Fin.val_cast, Fin.val_castAdd]
  rw [dite_eq_left (by omega)]
  apply idemMap_eq_of_indices
  all_goals
    apply Fin.ext
    simp [inl'_eval]

/-- Restricting to the right block gives the constant simplex. -/
theorem nerve_map_inr'_appendIdempotentBlock {p q : SimplexCategory}
    (f : ComposableArrows WalkingIdempotent.{u} p.len) :
    Idem.map (inr' p q).op (appendIdempotentBlock q f) =
      (Functor.const (Fin (q.len + 1))).obj (SingleObj.star _) := by
  refine ComposableArrows.ext (fun _ ↦ Subsingleton.elim _ _) ?_
  intro i hi
  change i < q.len at hi
  refine Eq.trans ?_ (idemHomTransport (Subsingleton.elim _ _) (Subsingleton.elim _ _) _).symm
  change appendArrow f ((inr' p q).toOrderHom ⟨i, by omega⟩)
    ((inr' p q).toOrderHom ⟨i + 1, by omega⟩)
    ((inr' p q).toOrderHom.monotone (Fin.mk_le_mk.2 (Nat.le_succ i))) = 1
  simp only [appendArrow, inr'_eval, Fin.val_cast, Fin.val_natAdd]
  have notLeft (j : ℕ) : ¬ p.len + 1 + j < p.len + 1 := by omega
  rw [dite_eq_right (notLeft _), ite_eq_right (notLeft _)]

/-- An arrow from the first block to the second represents the idempotent. -/
theorem appendIdempotentBlock_map_cross {p q : SimplexCategory}
    (f : ComposableArrows WalkingIdempotent.{u} p.len)
    (i : Fin (p.len + 1)) (j : Fin (q.len + 1))
    (h : (inl' p q).toOrderHom i ⟶ (inr' p q).toOrderHom j) :
    (appendIdempotentBlock q f).map h = ULift.up WalkingIdempotentEnd.idempotent := by
  change appendArrow f _ _ (leOfHom h) = _
  have hLeft : ((inl' p q).toOrderHom i).val < p.len + 1 := by
    simpa only [inl'_eval, Fin.val_cast, Fin.val_castAdd] using i.isLt
  have hRight : ¬ ((inr' p q).toOrderHom j).val < p.len + 1 := by
    simp only [inr'_eval, Fin.val_cast, Fin.val_natAdd]
    omega
  simp [appendArrow, hLeft, hRight]

example :
    (appendIdempotentBlock ⦋0⦌
      (ComposableArrows.mk₀ (SingleObj.star (ULift.{u} WalkingIdempotentEnd)))).map' 0 1 ≠
        (1 : ULift.{u} WalkingIdempotentEnd) := by
  change ULift.up WalkingIdempotentEnd.idempotent ≠ (1 : ULift.{u} WalkingIdempotentEnd)
  decide

end LeanFormalizations.Quasicategories
