module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Strict enriched overcategories

Immediately before HTT Remark 1.2.9.1 the ordinary overcategory is enriched by
taking the subspaces of strictly commuting triangles. Over a cartesian monoidal
base these are fibers of postcomposition over the structure maps. Keeping the
fiber choices explicit allows concrete subspaces as well as abstract pullbacks.

This construction concerns the entire strict slice. The equivalence cited in
the remark concerns the bifibrant objects of a model category slice.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst toUnit toUnit_unique)

universe w v u h

namespace LeanFormalizations.Quasicategories.EnrichedOver

noncomputable section

/-- Chosen strict hom fibers for the ordinary overcategory of `X`. -/
structure Fibers (V : Type w) [Category.{v} V] [CartesianMonoidalCategory V]
    {C : Type u} [Category.{h} C] [EnrichedOrdinaryCategory V C] (X : C) where
  obj : Over X → Over X → V
  ι : ∀ a b, obj a b ⟶ a.left ⟶[V] b.left
  isPullback : ∀ a b, IsPullback (ι a b) (toUnit _)
    (eHomWhiskerLeft V a.left b.hom) (eHomEquiv V a.hom)

namespace Fibers

variable (V : Type w) [Category.{v} V] [CartesianMonoidalCategory V]
  {C : Type u} [Category.{h} C] [EnrichedOrdinaryCategory V C]

/-- The canonical choice over a base with pullbacks. -/
def ofHasPullbacks [HasPullbacks V] (X : C) : Fibers V X where
  obj a b := pullback (eHomWhiskerLeft V a.left b.hom) (eHomEquiv V a.hom)
  ι a b := pullback.fst _ _
  isPullback a b := by
    rw [toUnit_unique (toUnit _) (pullback.snd (eHomWhiskerLeft V a.left b.hom)
      (eHomEquiv V a.hom))]
    exact IsPullback.of_hasPullback _ _

variable {V} {X : C} (F : Fibers V X)

theorem hom_ext {a b : Over X} {W : V} {f g : W ⟶ F.obj a b}
    (h : f ≫ F.ι a b = g ≫ F.ι a b) : f = g :=
  (F.isPullback a b).hom_ext h (toUnit_unique _ _)

/-- The enriched triangle commutes for every parameter object. -/
@[reassoc]
theorem triangle (a b : Over X) :
    F.ι a b ≫ eHomWhiskerLeft V a.left b.hom = toUnit _ ≫ eHomEquiv V a.hom :=
  (F.isPullback a b).w

private theorem point_postcomp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    eHomEquiv V f ≫ eHomWhiskerLeft V A g = eHomEquiv V (f ≫ g) := by
  rw [eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]
  rfl

/-- The point represented by an ordinary commuting triangle. -/
def point {a b : Over X} (f : a ⟶ b) : 𝟙_ V ⟶ F.obj a b :=
  (F.isPullback a b).lift (eHomEquiv V f.left) (𝟙 _) (by
    rw [point_postcomp, Over.w, Category.id_comp])

@[reassoc (attr := simp)]
theorem point_ι {a b : Over X} (f : a ⟶ b) :
    F.point f ≫ F.ι a b = eHomEquiv V f.left :=
  (F.isPullback a b).lift_fst _ _ _

/-- Unit points recover exactly the arrows of the existing ordinary slice. -/
def homEquiv {a b : Over X} : (a ⟶ b) ≃ (𝟙_ V ⟶ F.obj a b) where
  toFun := F.point
  invFun p := Over.homMk ((eHomEquiv V).symm (p ≫ F.ι a b)) (by
    apply (eHomEquiv V).injective
    rw [← point_postcomp, Equiv.apply_symm_apply, Category.assoc, F.triangle]
    simp)
  left_inv f := by
    apply Over.OverMorphism.ext
    change (eHomEquiv V).symm (F.point f ≫ F.ι a b) = _
    rw [F.point_ι, Equiv.symm_apply_apply]
  right_inv p := by
    apply F.hom_ext
    rw [F.point_ι]
    exact Equiv.apply_symm_apply _ _

/-- Composing with a constant family of structure arrows gives a constant
family, with the extra parameter forgotten. -/
theorem triangle_tensor (a b : Over X) (W : V) :
    (F.ι a b ⊗ₘ (toUnit W ≫ eHomEquiv V b.hom)) ≫ eComp V a.left b.left X =
      toUnit _ ≫ eHomEquiv V a.hom := by
  have h : (F.ι a b ⊗ₘ toUnit W) = fst _ _ ≫ F.ι a b ≫ (ρ_ _).inv := by
    apply (cancel_mono (ρ_ _).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      CartesianMonoidalCategory.rightUnitor_hom, CartesianMonoidalCategory.tensorHom_fst]
  rw [← tensorHom_comp_whiskerLeft_assoc, h, Category.assoc, Category.assoc]
  change fst _ _ ≫ F.ι a b ≫ eHomWhiskerLeft V a.left b.hom = _
  rw [F.triangle, CartesianMonoidalCategory.comp_toUnit_assoc]

/-- Composition induced by the ambient enriched composition. -/
def comp (a b c : Over X) : F.obj a b ⊗ F.obj b c ⟶ F.obj a c :=
  (F.isPullback a c).lift ((F.ι a b ⊗ₘ F.ι b c) ≫ eComp V a.left b.left c.left)
    (toUnit _) (by
      rw [Category.assoc, eComp_eHomWhiskerLeft, tensorHom_comp_whiskerLeft_assoc, F.triangle,
        F.triangle_tensor])

@[reassoc (attr := simp)]
theorem comp_ι (a b c : Over X) :
    F.comp a b c ≫ F.ι a c = (F.ι a b ⊗ₘ F.ι b c) ≫ eComp V a.left b.left c.left :=
  (F.isPullback a c).lift_fst _ _ _

/-- The strict enrichment of the ordinary overcategory, with the chosen
fibers as its hom objects. Install locally to specify the fiber choices. -/
@[instance_reducible]
def enrichment : EnrichedOrdinaryCategory V (Over X) where
  Hom := F.obj
  id a := F.point (𝟙 a)
  comp := F.comp
  id_comp a b := by
    apply F.hom_ext
    rw [Category.assoc, Category.assoc, F.comp_ι, whiskerRight_comp_tensorHom_assoc,
      F.point_ι, Over.id_left, eHomEquiv_id, leftUnitor_inv_comp_tensorHom_assoc,
      e_id_comp, Category.comp_id, Category.id_comp]
  comp_id a b := by
    apply F.hom_ext
    rw [Category.assoc, Category.assoc, F.comp_ι, whiskerLeft_comp_tensorHom_assoc,
      F.point_ι, Over.id_left, eHomEquiv_id, rightUnitor_inv_comp_tensorHom_assoc,
      e_comp_id, Category.comp_id, Category.id_comp]
  assoc a b c d := by
    apply F.hom_ext
    rw [Category.assoc, Category.assoc, Category.assoc, F.comp_ι, F.comp_ι,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, F.comp_ι, F.comp_ι,
      ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_inv_naturality_assoc, e_assoc]
  homEquiv := F.homEquiv
  homEquiv_id _ := rfl
  homEquiv_comp {a b c} f g := by
    apply F.hom_ext
    change F.point (f ≫ g) ≫ F.ι a c =
      ((λ_ _).inv ≫ (F.point f ⊗ₘ F.point g) ≫ F.comp a b c) ≫ F.ι a c
    rw [F.point_ι, Over.comp_left, eHomEquiv_comp, Category.assoc, Category.assoc,
      F.comp_ι, tensorHom_comp_tensorHom_assoc, F.point_ι, F.point_ι]

/-- The enriched projection with the fiber inclusions as its maps on homs. -/
def forget : letI := F.enrichment; EnrichedFunctor V (Over X) C :=
  letI := F.enrichment
  { obj := fun a => a.left
    map := F.ι
    map_id := fun a => by
      change F.point (𝟙 a) ≫ F.ι a a = _
      rw [F.point_ι, Over.id_left, eHomEquiv_id]
    map_comp := F.comp_ι }

/-- The underlying arrow of the enriched projection is the ordinary
forgetful functor's map. -/
theorem forget_map {a b : Over X} (f : a ⟶ b) :
    letI := F.enrichment
    eHomEquiv V f ≫ F.forget.map a b = eHomEquiv V ((Over.forget X).map f) :=
  F.point_ι f

end Fibers

end

end LeanFormalizations.Quasicategories.EnrichedOver
