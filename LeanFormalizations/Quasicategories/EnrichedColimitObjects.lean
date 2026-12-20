module

public import LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
public import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Object functions of colimits of simplicial categories

The object functor has a right adjoint: the simplicial category with the chosen
objects and terminal simplicial set for every hom. Consequently it preserves
supplied colimits. In particular, an attachment along a walking-arrow map
preserves the old object set even when the two attaching labels coincide.
These facts supply object-label compatibility for the relative extensions in
HTT A.3.2.24.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra EnrichedCategory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories.EnrichedColimitObjects

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory

noncomputable section

/-- An object function uniquely specifies an enriched functor into the category
with terminal homs. -/
@[expose] def toCodiscrete {C : SCat.{u}} {D : Type u} (f : C → D) : C ⟶ unitHoms D where
  obj := f
  map _ _ := toUnit _
  map_id _ := toUnit_unique _ _
  map_comp _ _ _ := toUnit_unique _ _

/-- Enriched functors into the category with terminal homs are determined by
their actual object functions. -/
theorem codiscrete_hom_ext {C : SCat.{u}} {D : Type u} {f g : C ⟶ unitHoms D}
    (h : f.obj = g.obj) : f = g := by
  refine EnrichedFunctor.ext _ (congrFun h) (fun x y ↦ ?_)
  exact toUnit_unique _ _

/-- The right adjoint functor acts by the given function on objects. -/
@[expose] def codiscreteFunctor : Type u ⥤ SCat.{u} where
  obj := unitHoms
  map f := toCodiscrete f
  map_id _ := codiscrete_hom_ext rfl
  map_comp _ _ := codiscrete_hom_ext rfl

/-- Actual enriched functors into the terminal-hom category classify functions
on the objects of the source. -/
@[expose] def objectsHomEquiv (C : SCat.{u}) (D : Type u) :
    (objects.obj C ⟶ D) ≃ (C ⟶ unitHoms D) where
  toFun f := toCodiscrete f
  invFun f := ↾f.obj
  left_inv _ := rfl
  right_inv _ := codiscrete_hom_ext rfl

/-- The classified enriched functor has the original object function. -/
theorem objectsHomEquiv_obj (C : SCat.{u}) (D : Type u) (f : objects.obj C ⟶ D) :
    (objectsHomEquiv C D f).obj = f := rfl

/-- The inverse classification reads the actual object function. -/
theorem objectsHomEquiv_symm (C : SCat.{u}) (D : Type u) (f : C ⟶ unitHoms D) :
    (objectsHomEquiv C D).symm f = ↾f.obj := rfl

/-- The actual object functor is left adjoint to the terminal-hom category functor. -/
def objectsAdjunction : objects.{u} ⊣ codiscreteFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := objectsHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ codiscrete_hom_ext rfl }

/-- The adjunction uses the specified classification of enriched functors. -/
theorem objectsAdjunction_homEquiv (C : SCat.{u}) (D : Type u) :
    objectsAdjunction.homEquiv C D = objectsHomEquiv C D := by
  rw [objectsAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The object functor preserves colimits whenever supplied, with arbitrary
index universes. -/
theorem objectsPreservesColimits : PreservesColimitsOfSize.{v, w} objects.{u} :=
  objectsAdjunction.leftAdjoint_preservesColimits

/-- Any supplied colimit cocone has jointly surjective object functions. -/
theorem objects_jointly_surjective {J : Type w} [Category.{v} J] {F : J ⥤ SCat.{u}}
    {c : Cocone F} (hc : IsColimit c) (x : c.pt) :
    ∃ (j : J) (y : F.obj j), (c.ι.app j).obj y = x := by
  let _ : PreservesColimitsOfSize.{v, w} objects.{u} := objectsPreservesColimits
  exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves objects hc) x

/-- The walking-arrow map is a bijection of object types, irrespective of its
map on forward homs. -/
theorem walkingArrow_objects_bijective {K L : SSet.{u}} (i : K ⟶ L) :
    Function.Bijective (walkingSimplicialArrow.map i).obj := by
  constructor
  · intro x y h
    cases x <;> cases y <;> first | rfl | cases h
  · intro y
    cases y
    · exact ⟨.source, rfl⟩
    · exact ⟨.target, rfl⟩

/-- In any supplied pushout along a map that is bijective on objects, the
opposite leg is bijective on objects. -/
theorem objects_bijective_of_isPushout {A B C D : SCat.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout f g i j) (hg : Function.Bijective g.obj) : Function.Bijective i.obj := by
  let _ : PreservesColimitsOfSize.{u, u} objects.{u} := objectsPreservesColimits
  let _ : IsIso (objects.map g) := (isIso_iff_bijective _).2 hg
  have := (objects.map_isPushout h).isIso_inl_of_isIso
  exact (isIso_iff_bijective (objects.map i)).1 inferInstance

/-- An attachment of a walking arrow changes only the hom data, and its old
object function is a bijection. The two attaching labels may coincide. -/
theorem walkingArrow_attachment_objects_bijective {K L : SSet.{u}} {B D : SCat.{u}}
    {i : K ⟶ L} {f : asSCat K ⟶ B} {j : B ⟶ D} {k : asSCat L ⟶ D}
    (h : IsPushout f (walkingSimplicialArrow.map i) j k) : Function.Bijective j.obj :=
  objects_bijective_of_isPushout h (walkingArrow_objects_bijective i)

/-- Attaching any supplied family of cells whose individual maps are bijective
on objects preserves the old object set. The coproducts may be the actual
unmarked enriched coproducts, including an empty family. -/
theorem attachCells_objects_bijective {α : Type v} {A B : α → SCat.{u}}
    {g : ∀ a, A a ⟶ B a} {X Y : SCat.{u}} {f : X ⟶ Y}
    (c : AttachCells.{w} g f) (hg : ∀ a, Function.Bijective (g a).obj) :
    Function.Bijective f.obj := by
  apply objects_bijective_of_isPushout c.isPushout
  let _ : PreservesColimitsOfSize.{w, w} objects.{u} := objectsPreservesColimits
  let h₁ := isColimitOfPreserves objects c.isColimit₁
  let h₂ := isColimitOfPreserves objects c.isColimit₂
  let e : ∀ k : c.ι, objects.obj (A (c.π k)) ≅ objects.obj (B (c.π k)) :=
    fun k ↦ (Equiv.ofBijective (g (c.π k)).obj (hg (c.π k))).toIso
  let s : Cocone ((Discrete.functor (fun k ↦ B (c.π k))) ⋙ objects) :=
    Cocone.mk (objects.obj c.cofan₁.pt) (Discrete.natTrans fun k ↦
      (e k.as).inv ≫ objects.map (c.cofan₁.inj k.as))
  let n := h₂.desc s
  have fac (k : c.ι) : objects.map (c.cofan₂.inj k) ≫ n = (e k).inv ≫ objects.map (c.cofan₁.inj k) :=
    h₂.fac s (.mk k)
  have eq (k : c.ι) : objects.map (c.cofan₁.inj k) ≫ objects.map c.m =
      (e k).hom ≫ objects.map (c.cofan₂.inj k) := by
    rw [← Functor.map_comp, c.hm, Functor.map_comp]
    rfl
  have hmn : objects.map c.m ≫ n = 𝟙 _ := by
    apply h₁.hom_ext
    rintro ⟨k⟩
    change objects.map (c.cofan₁.inj k) ≫ objects.map c.m ≫ n =
      objects.map (c.cofan₁.inj k) ≫ 𝟙 _
    rw [← Category.assoc, eq, Category.assoc, fac, Iso.hom_inv_id_assoc, Category.comp_id]
  have hnm : n ≫ objects.map c.m = 𝟙 _ := by
    apply h₂.hom_ext
    rintro ⟨k⟩
    change objects.map (c.cofan₂.inj k) ≫ n ≫ objects.map c.m =
      objects.map (c.cofan₂.inj k) ≫ 𝟙 _
    rw [← Category.assoc, fac, Category.assoc, eq, Iso.inv_hom_id_assoc, Category.comp_id]
  exact (isIso_iff_bijective (objects.map c.m)).1 ⟨⟨n, hmn, hnm⟩⟩

/-- Every supplied stage consisting of walking-arrow cells preserves the object set. -/
theorem walkingArrow_cells_objects_bijective {α : Type v} {A B : α → SSet.{u}}
    {g : ∀ a, A a ⟶ B a} {X Y : SCat.{u}} {f : X ⟶ Y}
    (c : AttachCells.{w} (fun a ↦ walkingSimplicialArrow.map (g a)) f) :
    Function.Bijective f.obj :=
  attachCells_objects_bijective c (fun a ↦ walkingArrow_objects_bijective (g a))

end
end LeanFormalizations.Quasicategories.EnrichedColimitObjects
