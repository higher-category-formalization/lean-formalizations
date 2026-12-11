module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction

/-!
# Restriction along the diagram in a simplicial overcategory

Changing the right factor in a join by a simplicial map induces restriction
of overcategories. The map agrees with the universal property in HTT
Proposition 1.2.9.2 for every free simplicial shape.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem join_map_change_right {U V K L : SSet.{u}} (f : U ⟶ V) (k : K ⟶ L) :
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 K) ≫ simplicialJoinBifunctor.map (𝟙 V ×ₘ k) =
      simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 L) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Restrict a map out of the join by precomposing with the map on its right factor. -/
def restrictJoinUnderRight {U K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X)
    (f : (simplicialJoinUnderRight L).obj U ⟶ Under.mk p) :
    (simplicialJoinUnderRight K).obj U ⟶ Under.mk (k ≫ p) :=
  Under.homMk (simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ f.right) (by
    let r : simplicialJoin U L ⟶ X := f.right
    change simplicialJoinInr U K ≫ (simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ r) = k ≫ p
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
    exact congrArg (k ≫ ·) (show simplicialJoinInr U L ≫ r = p from Under.w f))

/-- Restriction of the fixed diagram induces a map of simplicial overcategories. -/
def leftJoinExtensionsRestrict {K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) :
    leftJoinExtensions p ⟶ leftJoinExtensions (k ≫ p) where
  app d := ↾fun f ↦ restrictJoinUnderRight (U := SSet.stdSimplex.obj d.unop) k p f
  naturality {d e} a := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Under.UnderMorphism.ext
    let r : simplicialJoin (SSet.stdSimplex.obj d.unop) L ⟶ X := f.right
    change simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫
      (simplicialJoinBifunctor.map (SSet.stdSimplex.map a.unop ×ₘ 𝟙 L) ≫ r) =
      simplicialJoinBifunctor.map (SSet.stdSimplex.map a.unop ×ₘ 𝟙 K) ≫
        (simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ r)
    rw [← Category.assoc, ← Category.assoc, join_map_change_right]

/-- Restriction commutes with the projection to the ambient simplicial set. -/
theorem leftJoinExtensionsRestrict_projection {K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) :
    leftJoinExtensionsRestrict k p ≫ leftJoinExtensionsProjection (k ≫ p) =
      leftJoinExtensionsProjection p := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  let r : simplicialJoin (SSet.stdSimplex.obj d.unop) L ⟶ X := f.right
  change SSet.yonedaEquiv (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫
      (simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ r)) =
    SSet.yonedaEquiv (simplicialJoinInl (SSet.stdSimplex.obj d.unop) L ≫ r)
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]

/-- Transporting a diagram by equality preserves its overcategory projection. -/
theorem leftJoinExtensions_transport_projection {D X : SSet.{u}}
    {p q : D ⟶ X} (h : p = q) :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsProjection q =
      leftJoinExtensionsProjection p := by
  subst q
  simp

/-- Under the join–slice adjunction, overcategory restriction is precomposition
by the actual join map on the right factor. -/
theorem leftJoinExtensionsRestrict_homEquiv {U K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X)
    (f : (simplicialJoinUnderRight L).obj U ⟶ Under.mk p) :
    (simplicialJoinUnderRightAdjunction L).homEquiv U (Under.mk p) f ≫
        leftJoinExtensionsRestrict k p =
      (simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk (k ≫ p))
        (restrictJoinUnderRight k p f) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply Under.UnderMorphism.ext
  change simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ k) ≫
      (((simplicialJoinUnderRightAdjunction L).homEquiv U (Under.mk p) f).app d x).right =
    (((simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk (k ≫ p))
      (restrictJoinUnderRight k p f)).app d x).right
  rw [simplicialJoinUnderRight_homEquiv_app_right, simplicialJoinUnderRight_homEquiv_app_right]
  let r : simplicialJoin U L ⟶ X := f.right
  change simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ k) ≫
      (simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 L) ≫ r) =
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 K) ≫
      (simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ r)
  rw [← Category.assoc, ← Category.assoc, join_map_change_right]

end

end LeanFormalizations.Quasicategories
