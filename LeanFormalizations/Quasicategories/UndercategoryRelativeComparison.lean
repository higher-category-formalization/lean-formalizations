module

public import LeanFormalizations.Quasicategories.UndercategoryRestriction

/-!
# Relative comparison of simplicial undercategories

Postcomposition of the ambient map commutes with restricting the fixed
diagram, giving the canonical map into the pullback in the first
assertion of HTT Proposition 2.1.2.1.
-/

@[expose] public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Postcomposition as a morphism in the category under the diagram shape. -/
def joinExtensionsPostcompUnder {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y) :
    Under.mk p ⟶ Under.mk (p ≫ q) :=
  Under.homMk q rfl

/-- Postcomposition with a simplicial map sends a join extension to an
extension of the postcomposed diagram. -/
def joinExtensionsPostcomp {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y) :
    joinExtensions p ⟶ joinExtensions (p ≫ q) :=
  ((joinExtensionsArrow K).map (joinExtensionsPostcompUnder p q)).left

/-- Postcomposition of undercategories lies over the ambient map. -/
theorem joinExtensionsPostcomp_projection {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y) :
    joinExtensionsPostcomp p q ≫ joinExtensionsProjection (p ≫ q) =
      joinExtensionsProjection p ≫ q :=
  Arrow.w ((joinExtensionsArrow K).map (joinExtensionsPostcompUnder p q))

/-- The adjunction compares postcomposition of undercategories with
postcomposition of the actual join extension. -/
theorem joinExtensionsPostcomp_homEquiv {K U X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y)
    (a : (simplicialJoinUnderLeft K).obj U ⟶ Under.mk p) :
    (simplicialJoinUnderLeftAdjunction K).homEquiv U (Under.mk p) a ≫
        joinExtensionsPostcomp p q =
      (simplicialJoinUnderLeftAdjunction K).homEquiv U (Under.mk (p ≫ q))
        (a ≫ joinExtensionsPostcompUnder p q) :=
  ((simplicialJoinUnderLeftAdjunction K).homEquiv_naturality_right a
    (joinExtensionsPostcompUnder p q)).symm

/-- Reassociating the diagram gives the identity change of ambient object
on its undercategory. -/
def joinExtensionsAssocIso {K L X Y : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    joinExtensions ((k ≫ p) ≫ q) ≅ joinExtensions (k ≫ p ≫ q) := by
  let e : Under.mk ((k ≫ p) ≫ q) ≅ Under.mk (k ≫ p ≫ q) :=
    Under.isoMk (Iso.refl Y) (by
      change ((k ≫ p) ≫ q) ≫ 𝟙 Y = k ≫ p ≫ q
      rw [Category.comp_id, Category.assoc])
  exact (joinExtensionsArrow K ⋙ Arrow.leftFunc).mapIso e

/-- Restricting the fixed diagram and postcomposing its ambient map commute
under the canonical reassociation of the resulting diagram. -/
theorem joinExtensionsRestrict_postcomp {K L X Y : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    joinExtensionsRestrict k p ≫ joinExtensionsPostcomp (k ≫ p) q ≫
      (joinExtensionsAssocIso k p q).hom =
    joinExtensionsPostcomp p q ≫ joinExtensionsRestrict k (p ≫ q) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  let r : simplicialJoin L (SSet.stdSimplex.obj d.unop) ⟶ X := a.right
  change ((simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ r) ≫ q) ≫ 𝟙 Y =
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ (r ≫ q)
  rw [Category.comp_id, Category.assoc]

/-- The canonical comparison of undercategories over a change of diagram and
a change of ambient simplicial set, as in HTT Proposition 2.1.2.1. -/
def joinExtensionsRelativeComparison {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    joinExtensions p ⟶ pullback
      (joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom)
      (joinExtensionsRestrict k (p ≫ q)) :=
  pullback.lift (joinExtensionsRestrict k p) (joinExtensionsPostcomp p q)
    (joinExtensionsRestrict_postcomp k p q)

/-- First projection of the relative comparison is restriction. -/
theorem joinExtensionsRelativeComparison_fst {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    joinExtensionsRelativeComparison k p q ≫ pullback.fst _ _ =
      joinExtensionsRestrict k p :=
  pullback.lift_fst _ _ _

/-- Second projection of the relative comparison is postcomposition. -/
theorem joinExtensionsRelativeComparison_snd {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    joinExtensionsRelativeComparison k p q ≫ pullback.snd _ _ =
      joinExtensionsPostcomp p q :=
  pullback.lift_snd _ _ _

end

end LeanFormalizations.Quasicategories
