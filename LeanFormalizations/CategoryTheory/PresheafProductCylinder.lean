module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Exact cylinders from products with an interval

Cisinski, *Higher Categories and Homotopical Algebra*, Definition 2.4.8
and the product construction of Example 2.4.10.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)

universe w v u

namespace LeanFormalizations.PresheafCylinder

variable {C : Type u} [Category.{v} C]

/-- A functorial cylinder with a monic joint boundary, the preservation
properties DH1 and the cartesian endpoint squares DH2. -/
structure IsExactCylinder [HasBinaryCoproducts C] (F : C ⥤ C) (e : Bool → (𝟭 C ⟶ F)) (π : F ⟶ 𝟭 C) : Prop where
  endpoint_projection (b : Bool) (X : C) : (e b).app X ≫ π.app X = 𝟙 X
  mono_boundary (X : C) : Mono (coprod.desc ((e false).app X) ((e true).app X))
  preservesColimits : PreservesColimitsOfSize.{w, w} F
  preservesMonomorphisms : F.PreservesMonomorphisms
  endpoint_pullback (b : Bool) {X Y : C} (f : X ⟶ Y) [Mono f] :
    IsPullback f ((e b).app X) ((e b).app Y) (F.map f)

namespace ProductCylinder

variable [CartesianMonoidalCategory C]
variable {T I : C} (hT : IsTerminal T)

/-- Insert the endpoint in the interval factor and leave the other factor
unchanged. -/
def endpoint (e : T ⟶ I) : 𝟭 C ⟶ tensorLeft I where
  app X := lift (hT.from X ≫ e) (𝟙 X)
  naturality X Y f := by
    change f ≫ _ = _ ≫ I ◁ f
    apply CartesianMonoidalCategory.hom_ext <;> simp [← Category.assoc]

/-- Forget the interval factor. -/
def projection (I : C) : tensorLeft I ⟶ 𝟭 C where
  app X := snd I X
  naturality X Y f := by
    change I ◁ f ≫ _ = _ ≫ f
    simp

/-- Each inserted endpoint is a section of the product projection. -/
theorem endpoint_projection (e : T ⟶ I) (X : C) :
    (endpoint hT e).app X ≫ (projection I).app X = 𝟙 X := by
  simp [endpoint, projection]

/-- For a product interval, the endpoint square is a pullback along every
map. In particular it is a pullback along the monomorphisms in DH2. -/
theorem endpoint_pullback (e : T ⟶ I) {X Y : C} (f : X ⟶ Y) :
    IsPullback f ((endpoint hT e).app X) ((endpoint hT e).app Y) ((tensorLeft I).map f) := by
  change IsPullback f _ _ (I ◁ f)
  apply IsPullback.mk' ((endpoint hT e).naturality f)
  · intro U a b _ h
    simpa [endpoint] using congrArg (· ≫ snd I X) h
  · intro U a d h
    change a ≫ (endpoint hT e).app Y = d ≫ I ◁ f at h
    refine ⟨d ≫ snd I X, ?_, ?_⟩
    · simpa [endpoint] using congrArg (· ≫ snd I Y) h.symm
    · apply CartesianMonoidalCategory.hom_ext
      · have ha := hT.comp_from a
        have hd := hT.comp_from (d ≫ snd I X)
        simpa only [Category.assoc, endpoint, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerLeft_fst, reassoc_of% ha, reassoc_of% hd] using
          congrArg (· ≫ fst I Y) h
      · simp [endpoint]

variable [HasBinaryCoproducts C] [MonoidalClosed C]

private def terminalProductIso (X : C) : X ≅ T ⊗ X where
  hom := lift (hT.from X) (𝟙 X)
  inv := snd T X
  hom_inv_id := by simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hT.hom_ext _ _
    · simp

/-- The joint boundary of the product cylinder is obtained by multiplying
the joint interval boundary by the cylinder's input. -/
theorem mono_boundary (e₀ e₁ : T ⟶ I) [Mono (coprod.desc e₀ e₁)] (X : C) :
    Mono (coprod.desc ((endpoint hT e₀).app X) ((endpoint hT e₁).app X)) := by
  let : BraidedCategory C := BraidedCategory.ofCartesianMonoidalCategory
  let F := tensorRight X
  let j : X ≅ F.obj T := terminalProductIso hT X
  have inl_eq : coprod.inl ≫ coprodComparison F T T ≫ F.map (coprod.desc e₀ e₁) = F.map e₀ := by
    rw [inl_coprodComparison_assoc, ← F.map_comp, coprod.inl_desc]
  have inr_eq : coprod.inr ≫ coprodComparison F T T ≫ F.map (coprod.desc e₀ e₁) = F.map e₁ := by
    rw [inr_coprodComparison_assoc, ← F.map_comp, coprod.inr_desc]
  have eq : coprod.map j.hom j.hom ≫ coprodComparison F T T ≫ F.map (coprod.desc e₀ e₁) =
      coprod.desc ((endpoint hT e₀).app X) ((endpoint hT e₁).app X) := by
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, inl_eq, coprod.inl_desc]
      change j.hom ≫ e₀ ▷ X = _
      apply CartesianMonoidalCategory.hom_ext <;> simp [j, terminalProductIso, endpoint]
    · rw [coprod.inr_map_assoc, inr_eq, coprod.inr_desc]
      change j.hom ≫ e₁ ▷ X = _
      apply CartesianMonoidalCategory.hom_ext <;> simp [j, terminalProductIso, endpoint]
  rw [← eq]
  let : IsIso (coprodComparison F T T) := by
    change IsIso (coprodComparison (tensorRight X) T T)
    infer_instance
  let : Mono (F.map (coprod.desc e₀ e₁)) := by
    change Mono ((tensorRight X).map (coprod.desc e₀ e₁))
    infer_instance
  infer_instance

/-- Cisinski 2.4.10. An interval given by a cylinder on the terminal object
induces an exact cylinder by taking its product with each object. -/
theorem isExact (e : Bool → (T ⟶ I)) [Mono (coprod.desc (e false) (e true))] :
    IsExactCylinder.{w} (tensorLeft I) (fun b => endpoint hT (e b)) (projection I) where
  endpoint_projection b := endpoint_projection hT (e b)
  mono_boundary := mono_boundary hT (e false) (e true)
  preservesColimits := inferInstance
  preservesMonomorphisms := inferInstance
  endpoint_pullback b {_ _} f _ := endpoint_pullback hT (e b) f

end ProductCylinder
end LeanFormalizations.PresheafCylinder
