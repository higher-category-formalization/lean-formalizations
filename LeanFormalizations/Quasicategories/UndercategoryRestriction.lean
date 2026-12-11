module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction

/-!
# Restriction along the diagram in a simplicial undercategory

Changing the left factor in a join induces restriction of undercategories.
The restriction commutes with the projection and with the universal property
of HTT Proposition 1.2.9.2 for every free simplicial shape.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem join_map_change_left {U V K L : SSet.{u}} (f : U ⟶ V) (k : K ⟶ L) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ f) ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 V) =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 U) ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ f) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- Restrict a map out of the join by precomposing with the map on its left factor. -/
def restrictJoinUnderLeft {U K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X)
    (f : (simplicialJoinUnderLeft L).obj U ⟶ Under.mk p) :
    (simplicialJoinUnderLeft K).obj U ⟶ Under.mk (k ≫ p) :=
  Under.homMk (simplicialJoinBifunctor.map (k ×ₘ 𝟙 U) ≫ f.right) (by
    let r : simplicialJoin L U ⟶ X := f.right
    change simplicialJoinInl K U ≫ (simplicialJoinBifunctor.map (k ×ₘ 𝟙 U) ≫ r) = k ≫ p
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact congrArg (k ≫ ·) (show simplicialJoinInl L U ≫ r = p from Under.w f))

/-- Restriction of the fixed diagram induces a map of simplicial undercategories. -/
def joinExtensionsRestrict {K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) :
    joinExtensions p ⟶ joinExtensions (k ≫ p) where
  app d := ↾fun f ↦ restrictJoinUnderLeft (U := SSet.stdSimplex.obj d.unop) k p f
  naturality {d e} a := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Under.UnderMorphism.ext
    let r : simplicialJoin L (SSet.stdSimplex.obj d.unop) ⟶ X := f.right
    change simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫
      (simplicialJoinBifunctor.map (𝟙 L ×ₘ SSet.stdSimplex.map a.unop) ≫ r) =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.map a.unop) ≫
        (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ r)
    rw [← Category.assoc, ← Category.assoc, join_map_change_left]

/-- Restriction commutes with the projection to the ambient simplicial set. -/
theorem joinExtensionsRestrict_projection {K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) :
    joinExtensionsRestrict k p ≫ joinExtensionsProjection (k ≫ p) =
      joinExtensionsProjection p := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  let r : simplicialJoin L (SSet.stdSimplex.obj d.unop) ⟶ X := f.right
  change SSet.yonedaEquiv (simplicialJoinInr K (SSet.stdSimplex.obj d.unop) ≫
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ r)) =
    SSet.yonedaEquiv (simplicialJoinInr L (SSet.stdSimplex.obj d.unop) ≫ r)
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- Under the join–slice adjunction, undercategory restriction is precomposition
by the actual join map on the left factor. -/
theorem joinExtensionsRestrict_homEquiv {U K L X : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X)
    (f : (simplicialJoinUnderLeft L).obj U ⟶ Under.mk p) :
    (simplicialJoinUnderLeftAdjunction L).homEquiv U (Under.mk p) f ≫
        joinExtensionsRestrict k p =
      (simplicialJoinUnderLeftAdjunction K).homEquiv U (Under.mk (k ≫ p))
        (restrictJoinUnderLeft k p f) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply Under.UnderMorphism.ext
  change simplicialJoinBifunctor.map (k ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) ≫
      (((simplicialJoinUnderLeftAdjunction L).homEquiv U (Under.mk p) f).app d x).right =
    (((simplicialJoinUnderLeftAdjunction K).homEquiv U (Under.mk (k ≫ p))
      (restrictJoinUnderLeft k p f)).app d x).right
  rw [simplicialJoinUnderLeft_homEquiv_app_right, simplicialJoinUnderLeft_homEquiv_app_right]
  let r : simplicialJoin L U ⟶ X := f.right
  change simplicialJoinBifunctor.map (k ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) ≫
      (simplicialJoinBifunctor.map (𝟙 L ×ₘ SSet.yonedaEquiv.symm x) ≫ r) =
    simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.yonedaEquiv.symm x) ≫
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 U) ≫ r)
  rw [← Category.assoc, ← Category.assoc, join_map_change_left]

end

end LeanFormalizations.Quasicategories
