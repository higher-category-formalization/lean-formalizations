module

public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Products of fixed-endpoint cylinder mapping fibers

The projections of a cartesian product identify its cylinder mapping fiber
with the product of the two projected fibers.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {X Y : SSet.{v}} (x y : (X ⊗ Y) _⦋0⦌)

/-- A pair of paths with common parameter is exactly a path of pairs. -/
theorem isIso_pair_paths : IsIso (lift (cylinderMappingFiberMap (fst X Y) x y)
    (cylinderMappingFiberMap (snd X Y) x y)) := by
  let A := cylinderMappingFiber ((fst X Y).app _ x) ((fst X Y).app _ y)
  let B := cylinderMappingFiber ((snd X Y).app _ x) ((snd X Y).app _ y)
  let p := cylinderMappingFiberMap (fst X Y) x y
  let q := cylinderMappingFiberMap (snd X Y) x y
  let a := cylinderMappingFiberHomEquiv ((fst X Y).app _ x) ((fst X Y).app _ y) (fst A B)
  let b := cylinderMappingFiberHomEquiv ((snd X Y).app _ x) ((snd X Y).app _ y) (snd A B)
  have h₀ : leftCylinderEndpoint 0 (A ⊗ B) ≫ lift a.val b.val = SSet.const x := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, a.property.1, SSet.const_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, b.property.1, SSet.const_comp]
  have h₁ : leftCylinderEndpoint 1 (A ⊗ B) ≫ lift a.val b.val = SSet.const y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, a.property.2, SSet.const_comp]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, b.property.2, SSet.const_comp]
  let r := (cylinderMappingFiberHomEquiv x y).symm ⟨lift a.val b.val, h₀, h₁⟩
  have hr : r ≫ lift p q = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      apply (cylinderMappingFiberHomEquiv _ _).injective
      apply Subtype.ext
      rw [cylinderMappingFiberMap_homEquiv]
      simp only [r, Equiv.apply_symm_apply]
      exact CartesianMonoidalCategory.lift_fst _ _
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      apply (cylinderMappingFiberHomEquiv _ _).injective
      apply Subtype.ext
      rw [cylinderMappingFiberMap_homEquiv]
      simp only [r, Equiv.apply_symm_apply]
      exact CartesianMonoidalCategory.lift_snd _ _
  have hm : Mono (lift p q) := by
    constructor
    intro T k l e
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    apply CartesianMonoidalCategory.hom_ext
    · have h := congrArg (· ≫ fst _ _) e
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst] at h
      rw [← cylinderMappingFiberMap_homEquiv, ← cylinderMappingFiberMap_homEquiv, h]
    · have h := congrArg (· ≫ snd _ _) e
      simp only [Category.assoc, CartesianMonoidalCategory.lift_snd] at h
      rw [← cylinderMappingFiberMap_homEquiv, ← cylinderMappingFiberMap_homEquiv, h]
  exact ⟨r, (cancel_mono (lift p q)).mp
    (by rw [Category.assoc, hr, Category.comp_id, Category.id_comp]), hr⟩


end

end LeanFormalizations.Quasicategories
