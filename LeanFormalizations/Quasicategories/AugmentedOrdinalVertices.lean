module

public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.Logic.Equiv.Fin.Basic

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

private def tensorVertexEquiv (X Y : AugmentedSimplexCategory) :
    Fin (vertexCount X) ⊕ Fin (vertexCount Y) ≃ Fin (vertexCount (X ⊗ Y)) :=
  finSumFinEquiv.trans (finCongr (vertexCount_tensor X Y).symm)

private theorem tensorVertexEquiv_inl (X Y : AugmentedSimplexCategory) (i : Fin (vertexCount X)) :
    tensorVertexEquiv X Y (Sum.inl i) = homOrderHomEquiv X (X ⊗ Y) (inl X Y) i := by
  apply Fin.ext
  rw [homOrderHomEquiv_inl_val]
  rfl

private theorem tensorVertexEquiv_inr (X Y : AugmentedSimplexCategory) (i : Fin (vertexCount Y)) :
    tensorVertexEquiv X Y (Sum.inr i) = homOrderHomEquiv Y (X ⊗ Y) (inr X Y) i := by
  apply Fin.ext
  rw [homOrderHomEquiv_inr_val]
  rfl

private theorem tensorVertexEquiv_naturality {X Y X' Y' : AugmentedSimplexCategory}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (homOrderHomEquiv (X ⊗ Y) (X' ⊗ Y') (f ⊗ₘ g) : _ → _) ∘ tensorVertexEquiv X Y =
      tensorVertexEquiv X' Y' ∘ Sum.map (homOrderHomEquiv X X' f) (homOrderHomEquiv Y Y' g) := by
  funext i
  cases i with
  | inl i =>
    simpa only [Function.comp_apply, Sum.map_inl, tensorVertexEquiv_inl, homOrderHomEquiv_comp,
      OrderHom.comp_coe] using
      congrArg (fun h ↦ homOrderHomEquiv X (X' ⊗ Y') h i) (inl_comp_tensorHom f g)
  | inr i =>
    simpa only [Function.comp_apply, Sum.map_inr, tensorVertexEquiv_inr, homOrderHomEquiv_comp,
      OrderHom.comp_coe] using
      congrArg (fun h ↦ homOrderHomEquiv Y (X' ⊗ Y') h i) (inr_comp_tensorHom f g)

/-- A map of ordered sums is surjective on vertices exactly when both of its
block maps are surjective. The blocks may be empty. -/
theorem homOrderHomEquiv_tensor_surjective_iff {X Y X' Y' : AugmentedSimplexCategory}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    Function.Surjective (homOrderHomEquiv (X ⊗ Y) (X' ⊗ Y') (f ⊗ₘ g)) ↔
      Function.Surjective (homOrderHomEquiv X X' f) ∧
        Function.Surjective (homOrderHomEquiv Y Y' g) := by
  rw [← (tensorVertexEquiv X Y).surjective_comp, tensorVertexEquiv_naturality,
    Equiv.comp_surjective _ (tensorVertexEquiv X' Y')]
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨j | j, hj⟩ := h (Sum.inl i)
      · exact ⟨j, Sum.inl.inj hj⟩
      · simp at hj
    · intro i
      obtain ⟨j | j, hj⟩ := h (Sum.inr i)
      · simp at hj
      · exact ⟨j, Sum.inr.inj hj⟩
  · exact fun ⟨hf, hg⟩ ↦ hf.sumMap hg

/-- The ordinary ordered sum of two epimorphisms is an epimorphism. -/
theorem epi_tensorHomOf {X Y X' Y' : SimplexCategory}
    (f : X ⟶ X') (g : Y ⟶ Y') [Epi f] [Epi g] :
    Epi (tensorHomOf f g) := by
  apply SimplexCategory.epi_iff_surjective.2
  exact (homOrderHomEquiv_tensor_surjective_iff
    (inclusion.map f) (inclusion.map g)).2
      ⟨SimplexCategory.epi_iff_surjective.1 inferInstance,
        SimplexCategory.epi_iff_surjective.1 inferInstance⟩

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
