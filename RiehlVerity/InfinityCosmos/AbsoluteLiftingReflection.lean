module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Reflection of specified absolute liftings under local full faithfulness

The factorization maps of a specified lift commute with the pseudofunctor's local
maps on 2-cells, after transport by its compositors. Reflect their bijectivity
using full faithfulness in the hom categories with codomains `B` and `A`.
Only target probes in the image are needed; no condition on the target objects
outside the image or a chosen inverse on objects is required.

This is the bicategorical prerequisite of [Hub #1610](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1610).
We use the characterization in Riehl–Verity, *Elements of ∞-Category Theory*,
Definition 2.3.5 as implemented by `AbsoluteLiftingRestriction`.
This result does not construct a lift or reflect its higher space of witnesses.

Mathlib's [pseudofunctor coherence API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Pseudofunctor.lean)
is Apache-2.0; see the original file for attribution.
-/

public section

open CategoryTheory Bicategory
open scoped Bicategory
namespace LeanFormalizations.InfinityCosmos.AbsoluteLiftingReflection
open LeanFormalizations.InfinityCosmos.AbsoluteLifting
universe u₁ v₁ w₁ u₂ v₂ w₂
variable {K : Type u₁} [Bicategory.{w₁,v₁} K]
  {L : Type u₂} [Bicategory.{w₂,v₂} L] (F : K ⥤ᵖ L)
  {A B C X : K} {f : B ⟶ A} {g : C ⟶ A}

/-- Map the specified right-lifting counit using the inverse compositor at its source. -/
@[expose] def mapRightLift : RightLift f g → RightLift (F.map f) (F.map g) :=
  fun t => RightLift.mk (F.map t.lift) ((F.mapComp t.lift f).inv ≫ F.map₂ t.counit)

/-- Map the specified left-lifting unit using the compositor at its target. -/
@[expose] def mapLeftLift : LeftLift f g → LeftLift (F.map f) (F.map g) :=
  fun t => LeftLift.mk (F.map t.lift) (F.map₂ t.unit ≫ (F.mapComp t.lift f).hom)

@[simp] theorem mapRightLift_lift (t : RightLift f g) :
    (mapRightLift F t).lift = F.map t.lift := rfl

@[simp] theorem mapRightLift_counit (t : RightLift f g) :
    (mapRightLift F t).counit = (F.mapComp t.lift f).inv ≫ F.map₂ t.counit := rfl

@[simp] theorem mapLeftLift_lift (t : LeftLift f g) :
    (mapLeftLift F t).lift = F.map t.lift := rfl

@[simp] theorem mapLeftLift_unit (t : LeftLift f g) :
    (mapLeftLift F t).unit = F.map₂ t.unit ≫ (F.mapComp t.lift f).hom := rfl

/-- Pasting the transported test cell agrees with transporting its right factor. -/
theorem rightFactor_square (t : RightLift f g) (h : X ⟶ C) (k : X ⟶ B)
    (β : k ⟶ h ≫ t.lift) :
    rightFactor (mapRightLift F t) (F.map h) (F.map k)
      (F.map₂ β ≫ (F.mapComp h t.lift).hom) =
      (F.mapComp k f).inv ≫ F.map₂ (rightFactor t h k β) ≫ (F.mapComp h g).hom := by
  simp [rightFactor, Category.assoc, comp_whiskerRight]

private theorem map₂_associator_inv {W Y Z Q : K} (x : W ⟶ Y) (y : Y ⟶ Z) (z : Z ⟶ Q) :
    F.map₂ (α_ x y z).inv =
      (F.mapComp x (y ≫ z)).hom ≫ F.map x ◁ (F.mapComp y z).hom ≫
        (α_ (F.map x) (F.map y) (F.map z)).inv ≫
        (F.mapComp x y).inv ▷ F.map z ≫ (F.mapComp (x ≫ y) z).inv := by
  apply (cancel_mono (F.map₂ (α_ x y z).hom)).mp
  rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id, F.map₂_associator]
  simp [Category.assoc]

/-- Pasting the transported test cell agrees with transporting its left factor. -/
theorem leftFactor_square (t : LeftLift f g) (h : X ⟶ C) (k : X ⟶ B)
    (β : h ≫ t.lift ⟶ k) :
    leftFactor (mapLeftLift F t) (F.map h) (F.map k)
      ((F.mapComp h t.lift).inv ≫ F.map₂ β) =
      (F.mapComp h g).inv ≫ F.map₂ (leftFactor t h k β) ≫ (F.mapComp k f).hom := by
  simp [leftFactor, Category.assoc, comp_whiskerRight, map₂_associator_inv]

private theorem bijective_of_transport {S S' T T' : Type*} (e : S ≃ S') (d : T ≃ T')
    (a : S → T) (b : S' → T') (h : ∀ x, b (e x) = d (a x))
    (hb : Function.Bijective b) : Function.Bijective a := by
  have eq : a = d.symm ∘ b ∘ e := by
    funext x
    change a x = d.symm (b (e x))
    rw [h, Equiv.symm_apply_apply]
  rw [eq]
  exact d.symm.bijective.comp (hb.comp e.bijective)

/-- A locally fully faithful pseudofunctor reflects absoluteness of a specified right lift. -/
theorem reflectAbsoluteRightLifting (ff : ∀ U V : K, (F.mapFunctor U V).FullyFaithful)
    (t : RightLift f g) (Ht : Nonempty (RightLift.IsAbsKan (mapRightLift F t))) :
    Nonempty (RightLift.IsAbsKan t) := by
  apply (isAbsKan_iff_bijective_rightFactor t).2
  intro X h k
  let e : (k ⟶ h ≫ t.lift) ≃ (F.map k ⟶ F.map h ≫ F.map t.lift) :=
    (ff X B).homEquiv.trans (Iso.homCongr (Iso.refl _) (F.mapComp h t.lift))
  let d : (k ≫ f ⟶ h ≫ g) ≃ (F.map k ≫ F.map f ⟶ F.map h ≫ F.map g) :=
    (ff X A).homEquiv.trans (Iso.homCongr (F.mapComp k f) (F.mapComp h g))
  refine bijective_of_transport e d _ (rightFactor (mapRightLift F t) (F.map h) (F.map k)) ?_ ?_
  · intro β
    change rightFactor (mapRightLift F t) (F.map h) (F.map k)
      (𝟙 (F.map k) ≫ F.map₂ β ≫ (F.mapComp h t.lift).hom) =
      (F.mapComp k f).inv ≫ F.map₂ (rightFactor t h k β) ≫ (F.mapComp h g).hom
    simpa only [Category.id_comp] using rightFactor_square F t h k β
  · exact (isAbsKan_iff_bijective_rightFactor (mapRightLift F t)).1 Ht (F.obj X) (F.map h) (F.map k)

/-- A locally fully faithful pseudofunctor reflects absoluteness of a specified left lift. -/
theorem reflectAbsoluteLeftLifting (ff : ∀ U V : K, (F.mapFunctor U V).FullyFaithful)
    (t : LeftLift f g) (Ht : Nonempty (LeftLift.IsAbsKan (mapLeftLift F t))) :
    Nonempty (LeftLift.IsAbsKan t) := by
  apply (isAbsKan_iff_bijective_leftFactor t).2
  intro X h k
  let e : (h ≫ t.lift ⟶ k) ≃ (F.map h ≫ F.map t.lift ⟶ F.map k) :=
    (ff X B).homEquiv.trans (Iso.homCongr (F.mapComp h t.lift) (Iso.refl _))
  let d : (h ≫ g ⟶ k ≫ f) ≃ (F.map h ≫ F.map g ⟶ F.map k ≫ F.map f) :=
    (ff X A).homEquiv.trans (Iso.homCongr (F.mapComp h g) (F.mapComp k f))
  refine bijective_of_transport e d _ (leftFactor (mapLeftLift F t) (F.map h) (F.map k)) ?_ ?_
  · intro β
    change leftFactor (mapLeftLift F t) (F.map h) (F.map k)
      ((F.mapComp h t.lift).inv ≫ F.map₂ β ≫ 𝟙 (F.map k)) =
      (F.mapComp h g).inv ≫ F.map₂ (leftFactor t h k β) ≫ (F.mapComp k f).hom
    simpa only [Category.comp_id] using leftFactor_square F t h k β
  · exact (isAbsKan_iff_bijective_leftFactor (mapLeftLift F t)).1 Ht (F.obj X) (F.map h) (F.map k)

end LeanFormalizations.InfinityCosmos.AbsoluteLiftingReflection
