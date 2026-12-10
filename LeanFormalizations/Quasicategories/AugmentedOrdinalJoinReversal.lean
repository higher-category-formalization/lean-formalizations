module

public import LeanFormalizations.Quasicategories.AugmentedOrdinalVertices
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Reversal of an augmented ordinal join

Reversing the actual ordered sum exchanges the factors and the two
canonical block inclusions. The augmented comparison includes empty
ordinals and is natural in arbitrary simplex-category maps.
-/

public section

open CategoryTheory MonoidalCategory

namespace AugmentedSimplexCategory

/-- Extend simplex reversal to fix the empty augmented ordinal. -/
@[expose]
def rev : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory :=
  WithInitial.map SimplexCategory.rev

/-- Reversing an augmented ordinal twice recovers it naturally. -/
def revCompRevIso : rev ⋙ rev ≅ 𝟭 AugmentedSimplexCategory :=
  NatIso.ofComponents (fun x ↦ match x with
    | .of _ => Iso.refl _
    | .star => Iso.refl _) (by
      intro x y f
      cases x with
      | star => exact WithInitial.starInitial.hom_ext _ _
      | of x =>
        cases y with
        | star => exact (WithInitial.false_of_to_star f).elim
        | of y =>
          change SimplexCategory.rev.map (SimplexCategory.rev.map (WithInitial.down f)) ≫ 𝟙 _ =
            𝟙 _ ≫ WithInitial.down f
          simp)

/-- Reversal is a self-inverse equivalence of augmented simplex categories. -/
def revEquivalence : AugmentedSimplexCategory ≌ AugmentedSimplexCategory where
  functor := rev
  inverse := rev
  unitIso := revCompRevIso.symm
  counitIso := revCompRevIso
  functor_unitIso_comp x := by
    cases x with
    | star => rfl
    | of x =>
      change rev.map (𝟙 (WithInitial.of x)) ≫ 𝟙 _ = 𝟙 _
      simp

theorem vertexCount_rev (x : AugmentedSimplexCategory) :
    vertexCount (rev.obj x) = vertexCount x := by
  cases x <;> rfl

/-- Reversing an ordered sum interchanges its two reversed factors. -/
def revTensorIso (x y : AugmentedSimplexCategory) :
    rev.obj (x ⊗ y) ≅ rev.obj y ⊗ rev.obj x :=
  eqToIso (Function.LeftInverse.injective ofVertexCount_vertexCount (by
    simp only [vertexCount_rev, vertexCount_tensor]
    exact Nat.add_comm _ _))

private theorem homOrderHomEquiv_eqToHom_val {x y : AugmentedSimplexCategory}
    (h : x = y) (i : Fin (vertexCount x)) :
    (homOrderHomEquiv x y (eqToHom h) i).val = i.val := by
  subst y
  simp

private theorem revTensorIso_val (x y : AugmentedSimplexCategory)
    (i : Fin (vertexCount (rev.obj (x ⊗ y)))) :
    (homOrderHomEquiv _ _ (revTensorIso x y).hom i).val = i.val := by
  unfold revTensorIso
  rw [eqToIso.hom]
  apply homOrderHomEquiv_eqToHom_val

private theorem homOrderHomEquiv_rev_val {x y : AugmentedSimplexCategory}
    (f : x ⟶ y) (i : Fin (vertexCount (rev.obj x))) :
    (homOrderHomEquiv _ _ (rev.map f) i).val =
      vertexCount y - 1 - (homOrderHomEquiv x y f (Fin.cast (vertexCount_rev x) i).rev).val := by
  cases x with
  | star => exact Fin.elim0 i
  | of x =>
    cases y with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of y =>
      let j : Fin (x.len + 1) := i
      change ((SimplexCategory.rev.map (WithInitial.down f)).toOrderHom j).val =
        (y.len + 1) - 1 - ((WithInitial.down f).toOrderHom j.rev).val
      refine (congrArg Fin.val (SimplexCategory.rev_map_apply (WithInitial.down f) j)).trans ?_
      simp only [Fin.val_rev]
      omega

/-- Reversal sends the first block inclusion to the second block inclusion. -/
theorem revTensorIso_inl (x y : AugmentedSimplexCategory) :
    rev.map (inl x y) ≫ (revTensorIso x y).hom = inr (rev.obj y) (rev.obj x) := by
  apply (homOrderHomEquiv _ _).injective
  ext i
  simp only [homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply, revTensorIso_val,
    homOrderHomEquiv_rev_val, homOrderHomEquiv_inl_val, homOrderHomEquiv_inr_val,
    vertexCount_tensor, vertexCount_rev, Fin.val_rev, Fin.val_cast]
  have hi : i.val < vertexCount x := i.isLt.trans_eq (vertexCount_rev x)
  omega

/-- Reversal sends the second block inclusion to the first block inclusion. -/
theorem revTensorIso_inr (x y : AugmentedSimplexCategory) :
    rev.map (inr x y) ≫ (revTensorIso x y).hom = inl (rev.obj y) (rev.obj x) := by
  apply (homOrderHomEquiv _ _).injective
  ext i
  simp only [homOrderHomEquiv_comp, OrderHom.comp_coe, Function.comp_apply, revTensorIso_val,
    homOrderHomEquiv_rev_val, homOrderHomEquiv_inl_val, homOrderHomEquiv_inr_val,
    vertexCount_tensor, Fin.val_rev, Fin.val_cast]
  have hi : i.val < vertexCount y := i.isLt.trans_eq (vertexCount_rev y)
  omega

/-- The comparison respects the action of the ordered sum on both morphisms. -/
theorem revTensorIso_naturality {x y x' y' : AugmentedSimplexCategory}
    (f : x ⟶ x') (g : y ⟶ y') :
    rev.map (f ⊗ₘ g) ≫ (revTensorIso x' y').hom =
      (revTensorIso x y).hom ≫ (rev.map g ⊗ₘ rev.map f) := by
  apply (cancel_epi (revTensorIso x y).inv).1
  simp only [Iso.inv_hom_id_assoc]
  apply tensorObj_hom_ext
  · have h : inl (rev.obj y) (rev.obj x) ≫ (revTensorIso x y).inv = rev.map (inr x y) := by
      rw [← revTensorIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (inl _ _) (revTensorIso x y).inv, h, ← Category.assoc,
      ← Functor.map_comp, inr_comp_tensorHom, Functor.map_comp, Category.assoc,
      revTensorIso_inr, inl_comp_tensorHom]
  · have h : inr (rev.obj y) (rev.obj x) ≫ (revTensorIso x y).inv = rev.map (inl x y) := by
      rw [← revTensorIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc (inr _ _) (revTensorIso x y).inv, h, ← Category.assoc,
      ← Functor.map_comp, inl_comp_tensorHom, Functor.map_comp, Category.assoc,
      revTensorIso_inl, inr_comp_tensorHom]

/-- Reversal is compatible with exchanging the two arguments of the ordinal sum functor. -/
def revTensorNatIso :
    tensor AugmentedSimplexCategory ⋙ rev ≅
      (rev.prod rev) ⋙ CategoryTheory.Prod.swap _ _ ⋙ tensor AugmentedSimplexCategory :=
  NatIso.ofComponents (fun xy ↦ revTensorIso xy.1 xy.2)
    (fun f ↦ revTensorIso_naturality f.1 f.2)

end AugmentedSimplexCategory
