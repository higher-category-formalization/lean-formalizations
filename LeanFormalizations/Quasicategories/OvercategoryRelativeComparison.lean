module

public import LeanFormalizations.Quasicategories.OvercategoryRestriction

/-!
# Relative comparison of simplicial overcategories

Postcomposition of the ambient map commutes with restricting the fixed
diagram, giving the canonical map into the pullback in the second
assertion of HTT Proposition 2.1.2.1.
-/

@[expose] public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Postcomposition with a simplicial map sends a join extension to an
extension of the postcomposed diagram. -/
def leftJoinExtensionsPostcomp {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensions p ⟶ leftJoinExtensions (p ≫ q) :=
  ((leftJoinExtensionsArrow K).map
    (Under.homMk (U := Under.mk p) (V := Under.mk (p ≫ q)) q rfl)).left

/-- Postcomposition of overcategories lies over the ambient map. -/
theorem leftJoinExtensionsPostcomp_projection {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensionsPostcomp p q ≫ leftJoinExtensionsProjection (p ≫ q) =
      leftJoinExtensionsProjection p ≫ q :=
  Arrow.w ((leftJoinExtensionsArrow K).map
    (Under.homMk (U := Under.mk p) (V := Under.mk (p ≫ q)) q rfl))

/-- The adjunction compares postcomposition of overcategories with
postcomposition of the actual join extension. -/
theorem leftJoinExtensionsPostcomp_homEquiv {K U X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y)
    (a : (simplicialJoinUnderRight K).obj U ⟶ Under.mk p) :
    (simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk p) a ≫
        leftJoinExtensionsPostcomp p q =
      (simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk (p ≫ q))
        (a ≫ Under.homMk (V := Under.mk (p ≫ q)) q rfl) :=
  ((simplicialJoinUnderRightAdjunction K).homEquiv_naturality_right a
    (Under.homMk (U := Under.mk p) (V := Under.mk (p ≫ q)) q rfl)).symm

/-- Reassociating the diagram gives the identity change of ambient object
on its overcategory. -/
def leftJoinExtensionsAssocIso {K L X Y : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensions ((k ≫ p) ≫ q) ≅ leftJoinExtensions (k ≫ p ≫ q) := by
  let e : Under.mk ((k ≫ p) ≫ q) ≅ Under.mk (k ≫ p ≫ q) :=
    Under.isoMk (Iso.refl Y) (by
      change ((k ≫ p) ≫ q) ≫ 𝟙 Y = k ≫ p ≫ q
      rw [Category.comp_id, Category.assoc])
  exact (leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).mapIso e

/-- Restricting the fixed diagram and postcomposing its ambient map commute
under the canonical reassociation of the resulting diagram. -/
theorem leftJoinExtensionsRestrict_postcomp {K L X Y : SSet.{u}} (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensionsRestrict k p ≫ leftJoinExtensionsPostcomp (k ≫ p) q ≫
      (leftJoinExtensionsAssocIso k p q).hom =
    leftJoinExtensionsPostcomp p q ≫ leftJoinExtensionsRestrict k (p ≫ q) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  let r : simplicialJoin (SSet.stdSimplex.obj d.unop) L ⟶ X := a.right
  change ((simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ r) ≫ q) ≫ 𝟙 Y =
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ (r ≫ q)
  rw [Category.comp_id, Category.assoc]

/-- The canonical comparison of overcategories over a change of diagram and
a change of ambient simplicial set, as in HTT Proposition 2.1.2.1. -/
def leftJoinExtensionsRelativeComparison {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensions p ⟶ pullback
      (leftJoinExtensionsPostcomp (k ≫ p) q ≫ (leftJoinExtensionsAssocIso k p q).hom)
      (leftJoinExtensionsRestrict k (p ≫ q)) :=
  pullback.lift (leftJoinExtensionsRestrict k p) (leftJoinExtensionsPostcomp p q)
    (leftJoinExtensionsRestrict_postcomp k p q)

/-- First projection of the relative comparison is restriction. -/
theorem leftJoinExtensionsRelativeComparison_fst {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensionsRelativeComparison k p q ≫ pullback.fst _ _ =
      leftJoinExtensionsRestrict k p :=
  pullback.lift_fst _ _ _

/-- Second projection of the relative comparison is postcomposition. -/
theorem leftJoinExtensionsRelativeComparison_snd {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensionsRelativeComparison k p q ≫ pullback.snd _ _ =
      leftJoinExtensionsPostcomp p q :=
  pullback.lift_snd _ _ _

end

end LeanFormalizations.Quasicategories
