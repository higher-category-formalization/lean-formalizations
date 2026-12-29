module

public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Internal Hom from a constant simplicial set

The internal Hom from the constant simplicial set at a type is the product
of copies of the target, with projections given by vertex evaluation.
This is the product identification in Cisinski 3.5.7.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private abbrev disc (V : Type u) : SSet.{u} := (SimplicialObject.const (Type u)).obj V

private noncomputable def constantDiagramSection {V : Type u} (v : V) (T : SSet.{u}) :
    T ⟶ disc V ⊗ T :=
  lift (SSet.const v) (𝟙 T)

private def assembleConstantDiagram {V : Type u} {T X : SSet.{u}} (f : V → (T ⟶ X)) :
    disc V ⊗ T ⟶ X where
  app d := ↾fun z ↦ (f z.1).app d z.2
  naturality {_ _} α := by
    apply ConcreteCategory.hom_ext
    rintro ⟨v, t⟩
    exact ConcreteCategory.congr_hom ((f v).naturality α) t

private theorem constantDiagramSection_assemble {V : Type u} {T X : SSet.{u}}
    (v : V) (f : V → (T ⟶ X)) :
    constantDiagramSection v T ≫ assembleConstantDiagram f = f v := rfl

private theorem constantDiagramSection_hom_ext {V : Type u} {T X : SSet.{u}}
    {f g : disc V ⊗ T ⟶ X}
    (h : ∀ v : V, constantDiagramSection v T ≫ f = constantDiagramSection v T ≫ g) :
    f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨v, t⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h v) d) t

private theorem constantDiagramSection_uncurry {V : Type u} {T X : SSet.{u}}
    (v : V) (f : T ⟶ (ihom (disc V)).obj X) :
    constantDiagramSection v T ≫ uncurry f =
      f ≫ PointwiseIsomorphisms.evaluation (disc V) X v := by
  simp only [constantDiagramSection, uncurry_eq, PointwiseIsomorphisms.evaluation,
    ← Category.assoc, lift_whiskerLeft, comp_lift, SSet.comp_const, Category.id_comp,
    Category.comp_id]

/-- Internal Hom from a constant simplicial set is the product indexed by its vertices. -/
noncomputable def constDiagramIhomIsoProduct (V : Type u) (X : SSet.{u}) :
    (ihom ((SimplicialObject.const (Type u)).obj V)).obj X ≅ ∏ᶜ (fun _ : V ↦ X) where
  hom := Pi.lift (fun v : V ↦ PointwiseIsomorphisms.evaluation (disc V) X v)
  inv := curry (assembleConstantDiagram (Pi.π (fun _ : V ↦ X)))
  hom_inv_id := by
    apply uncurry_injective
    apply constantDiagramSection_hom_ext
    intro v
    rw [constantDiagramSection_uncurry, constantDiagramSection_uncurry, Category.id_comp,
      Category.assoc, ← constantDiagramSection_uncurry, uncurry_curry,
      constantDiagramSection_assemble, Pi.lift_comp_π]
  inv_hom_id := by
    apply Pi.hom_ext
    intro v
    rw [Category.assoc, Pi.lift_comp_π, ← constantDiagramSection_uncurry, uncurry_curry,
      constantDiagramSection_assemble, Category.id_comp]

/-- Each product projection is the actual evaluation at its indexing vertex. -/
@[reassoc (attr := simp)]
theorem constDiagramIhomIsoProduct_hom_π (V : Type u) (X : SSet.{u}) (v : V) :
    (constDiagramIhomIsoProduct V X).hom ≫ Pi.π (fun _ : V ↦ X) v =
      PointwiseIsomorphisms.evaluation ((SimplicialObject.const (Type u)).obj V) X v :=
  Pi.lift_comp_π _ v

end LeanFormalizations.Quasicategories
