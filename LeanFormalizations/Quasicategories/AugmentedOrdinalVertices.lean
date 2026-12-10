module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# Vertex coordinates on augmented ordinals

The ordered sum of HTT Definition 1.2.8.1 is obtained by placing the
vertices of the second ordinal after those of the first. These coordinates
use Mathlib's actual augmented simplex category, including its empty ordinal.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace AugmentedSimplexCategory

/-- The number of vertices of an augmented ordinal. -/
@[expose] def vertexCount : AugmentedSimplexCategory → ℕ
  | .star => 0
  | .of X => X.len + 1

/-- The augmented ordinal with a specified number of vertices. -/
@[expose] def ofVertexCount : ℕ → AugmentedSimplexCategory
  | 0 => .star
  | n + 1 => .of ⦋n⦌

@[simp] theorem vertexCount_ofVertexCount (n : ℕ) :
    vertexCount (ofVertexCount n) = n := by
  cases n <;> rfl

@[simp] theorem ofVertexCount_vertexCount (X : AugmentedSimplexCategory) :
    ofVertexCount (vertexCount X) = X := by
  cases X with
  | star => rfl
  | of X => cases X; rfl

/-- Morphisms in the augmented simplex category are monotone maps on vertices. -/
@[expose] def homOrderHomEquiv (X Y : AugmentedSimplexCategory) :
    (X ⟶ Y) ≃ (Fin (vertexCount X) →o Fin (vertexCount Y)) :=
  match X, Y with
  | .star, Y =>
    { toFun := fun _ ↦ ⟨Fin.elim0, fun {i} ↦ Fin.elim0 i⟩
      invFun := fun _ ↦ WithInitial.starInitial.to Y
      left_inv := fun _ ↦ WithInitial.starInitial.hom_ext _ _
      right_inv := fun _ ↦ OrderHom.ext _ _ (funext fun i ↦ Fin.elim0 i) }
  | .of _, .star =>
    { toFun := fun f ↦ (WithInitial.false_of_to_star f).elim
      invFun := fun f ↦ Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩)
      left_inv := fun f ↦ (WithInitial.false_of_to_star f).elim
      right_inv := fun f ↦ Fin.elim0 (f ⟨0, Nat.zero_lt_succ _⟩) }
  | .of _, .of _ =>
    { toFun := fun f ↦ (WithInitial.down f).toOrderHom
      invFun := fun f ↦ AugmentedSimplexCategory.inclusion.map (SimplexCategory.Hom.mk f)
      left_inv := fun f ↦ SimplexCategory.Hom.mk_toOrderHom (WithInitial.down f)
      right_inv := SimplexCategory.Hom.toOrderHom_mk }

@[simp] theorem homOrderHomEquiv_id (X : AugmentedSimplexCategory) :
    homOrderHomEquiv X X (𝟙 X) = OrderHom.id := by
  cases X with
  | star => exact OrderHom.ext _ _ (funext fun i ↦ Fin.elim0 i)
  | of X => rfl

@[simp] theorem homOrderHomEquiv_comp {X Y Z : AugmentedSimplexCategory}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    homOrderHomEquiv X Z (f ≫ g) =
      (homOrderHomEquiv Y Z g).comp (homOrderHomEquiv X Y f) := by
  cases X with
  | star => exact OrderHom.ext _ _ (funext fun i ↦ Fin.elim0 i)
  | of X =>
    cases Y with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of Y =>
      cases Z with
      | star => exact (WithInitial.false_of_to_star g).elim
      | of Z => rfl

/-- The ordered sum adds vertex counts, with the empty ordinal of size zero. -/
@[simp] theorem vertexCount_tensor (X Y : AugmentedSimplexCategory) :
    vertexCount (X ⊗ Y) = vertexCount X + vertexCount Y := by
  cases X <;> cases Y <;>
    simp [vertexCount, MonoidalCategoryStruct.tensorObj, AugmentedSimplexCategory.tensorObj]
  omega

/-- The left block inclusion keeps the vertex index. -/
theorem homOrderHomEquiv_inl_val (X Y : AugmentedSimplexCategory) (i : Fin (vertexCount X)) :
    (homOrderHomEquiv X (X ⊗ Y) (inl X Y) i).val = i.val := by
  cases X with
  | star => exact Fin.elim0 i
  | of X =>
    cases Y with
    | star => rfl
    | of Y => exact congrArg Fin.val (inl'_eval X Y i)

/-- The right block inclusion shifts the vertex index by the left vertex count. -/
theorem homOrderHomEquiv_inr_val (X Y : AugmentedSimplexCategory) (i : Fin (vertexCount Y)) :
    (homOrderHomEquiv Y (X ⊗ Y) (inr X Y) i).val = vertexCount X + i.val := by
  cases Y with
  | star => exact Fin.elim0 i
  | of Y =>
    cases X with
    | star => exact (Nat.zero_add _).symm
    | of X => exact congrArg Fin.val (inr'_eval X Y i)

-- The middle vertex of [2] remains at 1, while vertex 1 of [1] moves to 4.
example : (homOrderHomEquiv _ _ (inl (.of ⦋2⦌) (.of ⦋1⦌))
    ⟨1, by decide⟩).val = 1 :=
  homOrderHomEquiv_inl_val _ _ _

example : (homOrderHomEquiv _ _ (inr (.of ⦋2⦌) (.of ⦋1⦌))
    ⟨1, by decide⟩).val = 4 :=
  homOrderHomEquiv_inr_val _ _ _

example : (homOrderHomEquiv _ _ (inr .star (.of ⦋2⦌))
    ⟨2, by decide⟩).val = 2 :=
  homOrderHomEquiv_inr_val _ _ _

end AugmentedSimplexCategory
