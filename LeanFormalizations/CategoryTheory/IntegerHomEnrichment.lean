module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# Integer-module enrichment of preadditive categories

For the pointed-base test of [HTT A.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912)
we need the actual tensor-unit classifiers, not just a computation with a graph.
The Hom modules below are the original additive Hom groups, and evaluation at
`1` identifies each original morphism with its enriched element.
-/

@[expose] public section
open CategoryTheory MonoidalCategory EnrichedCategory
open scoped TensorProduct

namespace LeanFormalizations.IntegerHomEnrichment
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev V := ModuleCat.{0} ℤ

/-- A module element classifies the linear map out of the tensor unit taking `1` to it. -/
def element {R : Type} [CommRing R] (M : ModuleCat.{0} R) : M ≃ (𝟙_ (ModuleCat R) ⟶ M) :=
  (LinearMap.ringLmapEquivSelf R R M).symm.toEquiv.trans (ModuleCat.homEquiv (M := ModuleCat.of R R) (N := M)).symm

@[simp] theorem element_one {R : Type} [CommRing R] {M : ModuleCat.{0} R} (m : M) :
    element M m (1 : R) = m := one_smul R m

theorem unit_ext {R : Type} [CommRing R] {M : ModuleCat.{0} R} {f g : 𝟙_ (ModuleCat R) ⟶ M}
    (h : f (1 : R) = g 1) : f = g := (element M).symm.injective h

variable (C : Type*) [Category.{0} C] [Preadditive C]

abbrev hom (x y : C) : V := ModuleCat.of ℤ (x ⟶ y)

def compose (x y z : C) : hom C x y ⊗ hom C y z ⟶ hom C x z :=
  ModuleCat.ofHom (TensorProduct.lift (Linear.comp (S := ℤ) x y z))

@[simp] theorem compose_tmul {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    compose C x y z (f ⊗ₜ[ℤ] g) = f ≫ g := rfl

/-- The enriched composition is exactly bilinear composition on the original Homs. -/
scoped instance ordinary : EnrichedOrdinaryCategory V C where
  Hom := hom C
  id x := element _ (𝟙 x)
  comp := compose C
  id_comp x y := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
    exact (congrArg (fun g : x ⟶ x ↦ g ≫ f) (element_one (M := hom C x x) (𝟙 x))).trans (Category.id_comp f)
  comp_id x y := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
    exact (congrArg (fun g : y ⟶ y ↦ f ≫ g) (element_one (M := hom C y y) (𝟙 y))).trans (Category.comp_id f)
  assoc w x y z := by
    apply ModuleCat.MonoidalCategory.tensor_ext₃; intro f g h
    exact Category.assoc f g h
  homEquiv {x y} := element (hom C x y)
  homEquiv_id _ := rfl
  homEquiv_comp {x y z} f g := by
    apply unit_ext
    exact (element_one (M := hom C x z) (f ≫ g)).trans
      (congrArg₂ (fun p : x ⟶ y ↦ fun q : y ⟶ z ↦ p ≫ q)
        (element_one (M := hom C x y) f).symm (element_one (M := hom C y z) g).symm)

variable {C} {D : Type*} [Category.{0} D] [Preadditive D]

/-- Every additive functor acts on these actual Hom modules. -/
def lift (F : C ⥤ D) [F.Additive] : EnrichedFunctor V C D where
  obj := F.obj
  map x y := ModuleCat.ofHom (F.mapLinearMap ℤ (X := x) (Y := y))
  map_id x := by
    apply unit_ext
    exact (congrArg F.map (element_one (M := hom C x x) (𝟙 x))).trans
      ((F.map_id x).trans (element_one (M := hom D (F.obj x) (F.obj x)) (𝟙 (F.obj x))).symm)
  map_comp x y z := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro f g
    exact F.map_comp f g

/-- Passing to the ordinary category of the enrichment does not change the
original action of an additive functor. -/
theorem lift_forget_map (F : C ⥤ D) [F.Additive] {x y : C} (f : x ⟶ y) :
    (lift F).forget.map ((ForgetEnrichment.equivInverse V C).map f) =
      (ForgetEnrichment.equivInverse V D).map (F.map f) := by
  apply congrArg (ForgetEnrichment.homOf V)
  apply unit_ext
  exact (congrArg F.map (element_one (M := hom C x y) f)).trans
    (element_one (M := hom D (F.obj x) (F.obj y)) (F.map f)).symm

/-- The ordinary strict category of small module-enriched categories. -/
abbrev Small := EnrichedCat.{0,1,0} V

@[instance_reducible] def strictCategory : Category Small where
  toCategoryStruct := EnrichedCat.bicategory.toCategoryStruct
  id_comp F := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id (𝟙 _ ≫ F.map x y)).trans (Category.id_comp _)
  comp_id F := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id (F.map x y ≫ 𝟙 _)).trans (Category.comp_id _)
  assoc F G H := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id ((F.map x y ≫ G.map _ _) ≫ H.map _ _)).trans (Category.assoc ..)

abbrev bundle (X : Type) [Category.{0} X] [Preadditive X] : Small := EnrichedCat.of V X

end
end LeanFormalizations.IntegerHomEnrichment
