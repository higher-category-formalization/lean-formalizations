module

public import LeanFormalizations.Quasicategories.SimplicialJoinAugmentation
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# Associativity of ordinary simplicial joins

The ordered-sum construction of HTT Definition 1.2.8.1 yields the
associator by applying the augmented Day associator and then restricting
to ordinary degrees. The terminal augmentation comparisons identify the
inputs formed by the two successive ordinary joins.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev restriction : AugmentedSSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op

private def augmentedJoinLeftComparison (X Y Z : SSet.{u}) :
    augmentedJoinBifunctor.obj (terminalAugmentation.obj (simplicialJoin X Y),
      terminalAugmentation.obj Z) ≅
    augmentedJoinBifunctor.obj
      (augmentedJoinBifunctor.obj (terminalAugmentation.obj X, terminalAugmentation.obj Y),
        terminalAugmentation.obj Z) :=
  augmentedJoinBifunctor.mapIso ((terminalAugmentationJoinIso X Y).prod (Iso.refl _))

private def augmentedJoinRightComparison (X Y Z : SSet.{u}) :
    augmentedJoinBifunctor.obj (terminalAugmentation.obj X,
      terminalAugmentation.obj (simplicialJoin Y Z)) ≅
    augmentedJoinBifunctor.obj
      (terminalAugmentation.obj X,
        augmentedJoinBifunctor.obj (terminalAugmentation.obj Y, terminalAugmentation.obj Z)) :=
  augmentedJoinBifunctor.mapIso ((Iso.refl _).prod (terminalAugmentationJoinIso Y Z))

/-- Rebracket the ordinary simplicial join using the augmented associator
and the comparisons for terminal augmentation. -/
def simplicialJoinAssociator (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  restriction.mapIso
    (augmentedJoinLeftComparison X Y Z ≪≫
      augmentedJoinAssociator (terminalAugmentation.obj X) (terminalAugmentation.obj Y)
        (terminalAugmentation.obj Z) ≪≫
      (augmentedJoinRightComparison X Y Z).symm)

private theorem augmentedJoinLeftComparison_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    CommSq
      (augmentedJoinBifunctor.map
        (terminalAugmentation.map (simplicialJoinBifunctor.map (f ×ₘ g)) ×ₘ
          terminalAugmentation.map h))
      (augmentedJoinLeftComparison X Y Z).hom
      (augmentedJoinLeftComparison X' Y' Z').hom
      (augmentedJoinBifunctor.map
        ((augmentedJoinBifunctor.map (terminalAugmentation.map f ×ₘ terminalAugmentation.map g))
          ×ₘ terminalAugmentation.map h)) := by
  apply augmentedJoinBifunctor.map_commSq
  constructor
  rw [prod_comp, prod_comp]
  apply Prod.hom_ext
  · exact terminalAugmentationJoinIso_naturality f g
  · change terminalAugmentation.map h ≫ 𝟙 _ = 𝟙 _ ≫ terminalAugmentation.map h
    simp

private theorem augmentedJoinRightComparison_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    CommSq
      (augmentedJoinBifunctor.map
        (terminalAugmentation.map f ×ₘ
          terminalAugmentation.map (simplicialJoinBifunctor.map (g ×ₘ h))))
      (augmentedJoinRightComparison X Y Z).hom
      (augmentedJoinRightComparison X' Y' Z').hom
      (augmentedJoinBifunctor.map
        (terminalAugmentation.map f ×ₘ
          (augmentedJoinBifunctor.map (terminalAugmentation.map g ×ₘ terminalAugmentation.map h)))) := by
  apply augmentedJoinBifunctor.map_commSq
  constructor
  rw [prod_comp, prod_comp]
  apply Prod.hom_ext
  · change terminalAugmentation.map f ≫ 𝟙 _ = 𝟙 _ ≫ terminalAugmentation.map f
    simp
  · exact terminalAugmentationJoinIso_naturality g h

/-- The associativity isomorphism is natural for the ordinary simplicial
join in all three factors. -/
theorem simplicialJoinAssociator_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (simplicialJoinAssociator X' Y' Z').hom =
      (simplicialJoinAssociator X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) := by
  have left := augmentedJoinLeftComparison_naturality f g h
  have right := (augmentedJoinRightComparison_naturality f g h).vert_inv
  have middle := CommSq.mk (augmentedJoinAssociator_naturality (terminalAugmentation.map f)
    (terminalAugmentation.map g) (terminalAugmentation.map h))
  exact (restriction.map_commSq (left.vert_comp (middle.vert_comp right))).w

end

end LeanFormalizations.Quasicategories
