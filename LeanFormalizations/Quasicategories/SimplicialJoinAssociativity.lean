module

public import LeanFormalizations.Quasicategories.SimplicialJoinAugmentation
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit

import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Associativity of ordinary simplicial joins

The ordered-sum construction of HTT Definition 1.2.8.1 yields the
associator by applying the augmented Day associator and then restricting
to ordinary degrees. The terminal augmentation comparisons identify the
inputs formed by the two successive ordinary joins.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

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

private theorem restrict_augmentedJoinInl (X Y : SSet.{u}) :
    restriction.map
      (augmentedJoinInl (terminalAugmentation.obj X) (terminalAugmentation.obj Y) PUnit.unit) =
    simplicialJoinInl X Y := by
  ext d x
  obtain ⟨d⟩ := d
  let X' := terminalAugmentation.obj X
  let Y' := terminalAugmentation.obj Y
  let J := augmentedJoinBifunctor.obj (X', Y')
  let a : AugmentedSimplexCategoryᵒᵖ := op (.of d)
  let η := augmentedOrdinalSum.lanUnit.app (X' ⊠ Y')
  change J.map (ρ_ a).hom (η.app (a, 𝟙_ AugmentedSimplexCategoryᵒᵖ) (x, PUnit.unit)) =
    η.app (a, 𝟙_ AugmentedSimplexCategoryᵒᵖ) (x, PUnit.unit)
  have hρ : (ρ_ a).hom = 𝟙 a := rfl
  exact types_congr_hom ((congrArg J.map hρ).trans (J.map_id a)) _

private theorem terminalAugmentation_map_inl (Y Z : SSet.{u}) :
    terminalAugmentation.map (simplicialJoinInl Y Z) ≫ (terminalAugmentationJoinIso Y Z).hom =
      augmentedJoinInl (terminalAugmentation.obj Y) (terminalAugmentation.obj Z) PUnit.unit := by
  apply NatTrans.ext
  funext d
  obtain ⟨d⟩ := d
  cases d with
  | star =>
    apply ConcreteCategory.hom_ext
    intro x
    let e := augmentedJoinEmptyValueIso (terminalAugmentation.obj Y) (terminalAugmentation.obj Z)
    exact e.toEquiv.injective (@Subsingleton.elim (PUnit.{u + 1} × PUnit.{u + 1}) inferInstance _ _)
  | of d =>
    rw [NatTrans.comp_app, terminalAugmentationJoinIso_hom_app_of]
    change (simplicialJoinInl Y Z).app (op d) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact (NatTrans.congr_app (restrict_augmentedJoinInl Y Z) (op d)).symm

private theorem restrict_terminalAugmentationJoinIso_hom (X Y : SSet.{u}) :
    restriction.map (terminalAugmentationJoinIso X Y).hom = 𝟙 (simplicialJoin X Y) := by
  apply NatTrans.ext
  funext d
  exact terminalAugmentationJoinIso_hom_app_of X Y d.unop

/-- Reassociating the ordinary join after inserting the left pair is the same
as joining the first factor to the inclusion of the middle factor. -/
theorem simplicialJoinInl_comp_associator (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (simplicialJoinAssociator X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) := by
  let X' := terminalAugmentation.obj X
  let Y' := terminalAugmentation.obj Y
  let Z' := terminalAugmentation.obj Z
  let z : Z'.obj (𝟙_ AugmentedSimplexCategoryᵒᵖ) := PUnit.unit
  have hl : augmentedJoinInl (terminalAugmentation.obj (simplicialJoin X Y)) Z' z ≫
        augmentedJoinBifunctor.map ((terminalAugmentationJoinIso X Y).hom ×ₘ 𝟙 Z') =
      (terminalAugmentationJoinIso X Y).hom ≫
        augmentedJoinInl (augmentedJoinBifunctor.obj (X', Y')) Z' z :=
    augmentedJoinInl_naturality_left (terminalAugmentationJoinIso X Y).hom z
  have hr : augmentedJoinBifunctor.map (𝟙 X' ×ₘ augmentedJoinInl Y' Z' z) ≫
      (augmentedJoinRightComparison X Y Z).inv =
        augmentedJoinBifunctor.map (𝟙 X' ×ₘ terminalAugmentation.map (simplicialJoinInl Y Z)) := by
    change augmentedJoinBifunctor.map (𝟙 X' ×ₘ augmentedJoinInl Y' Z' z) ≫
      augmentedJoinBifunctor.map (𝟙 X' ×ₘ (terminalAugmentationJoinIso Y Z).inv) = _
    rw [← Functor.map_comp, prod_comp, Category.id_comp, ← terminalAugmentation_map_inl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← restrict_augmentedJoinInl]
  change restriction.map _ ≫ restriction.map
      ((augmentedJoinLeftComparison X Y Z).hom ≫ (augmentedJoinAssociator X' Y' Z').hom ≫
        (augmentedJoinRightComparison X Y Z).inv) = _
  rw [← restriction.map_comp, ← Category.assoc]
  change restriction.map
      ((augmentedJoinInl _ Z' PUnit.unit ≫
        augmentedJoinBifunctor.map ((terminalAugmentationJoinIso X Y).hom ×ₘ 𝟙 Z')) ≫ _) = _
  rw [hl, Category.assoc, ← Category.assoc
    (augmentedJoinInl (augmentedJoinBifunctor.obj (X', Y')) Z' z),
    augmentedJoinInl_comp_associator X' Y' Z' z,
    hr, restriction.map_comp, restrict_terminalAugmentationJoinIso_hom]
  erw [Category.id_comp]
  exact congrArg (fun f ↦ restriction.map (augmentedJoinBifunctor.map
    (f ×ₘ terminalAugmentation.map (simplicialJoinInl Y Z)))) (terminalAugmentation.map_id X).symm

private theorem restrict_augmentedJoinInr (X Y : SSet.{u}) :
    restriction.map
      (augmentedJoinInr (terminalAugmentation.obj X) (terminalAugmentation.obj Y) PUnit.unit) =
    simplicialJoinInr X Y := by
  ext d y
  obtain ⟨d⟩ := d
  let X' := terminalAugmentation.obj X
  let Y' := terminalAugmentation.obj Y
  let J := augmentedJoinBifunctor.obj (X', Y')
  let a : AugmentedSimplexCategoryᵒᵖ := op (.of d)
  let η := augmentedOrdinalSum.lanUnit.app (X' ⊠ Y')
  change J.map (λ_ a).hom (η.app (𝟙_ AugmentedSimplexCategoryᵒᵖ, a) (PUnit.unit, y)) =
    η.app (𝟙_ AugmentedSimplexCategoryᵒᵖ, a) (PUnit.unit, y)
  have hLeftUnit : (λ_ a).hom = 𝟙 a := rfl
  exact types_congr_hom ((congrArg J.map hLeftUnit).trans (J.map_id a)) _

private theorem terminalAugmentation_map_inr (X Y : SSet.{u}) :
    terminalAugmentation.map (simplicialJoinInr X Y) ≫ (terminalAugmentationJoinIso X Y).hom =
      augmentedJoinInr (terminalAugmentation.obj X) (terminalAugmentation.obj Y) PUnit.unit := by
  apply NatTrans.ext
  funext d
  obtain ⟨d⟩ := d
  cases d with
  | star =>
    apply ConcreteCategory.hom_ext
    intro x
    let e := augmentedJoinEmptyValueIso (terminalAugmentation.obj X) (terminalAugmentation.obj Y)
    exact e.toEquiv.injective (@Subsingleton.elim (PUnit.{u + 1} × PUnit.{u + 1}) inferInstance _ _)
  | of d =>
    rw [NatTrans.comp_app, terminalAugmentationJoinIso_hom_app_of]
    change (simplicialJoinInr X Y).app (op d) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact (NatTrans.congr_app (restrict_augmentedJoinInr X Y) (op d)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Reassociation carries the join of the right inclusion in the first
pair with the last factor to the right inclusion of the last pair. -/
theorem simplicialJoinMapInr_comp_associator (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫
        (simplicialJoinAssociator X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) := by
  let X' := terminalAugmentation.obj X
  let Y' := terminalAugmentation.obj Y
  let Z' := terminalAugmentation.obj Z
  let W := augmentedJoinBifunctor.obj (Y', Z')
  let q := terminalAugmentationJoinIso Y Z
  have hleft : augmentedJoinBifunctor.map
      (terminalAugmentation.map (simplicialJoinInr X Y) ×ₘ 𝟙 Z') ≫
        (augmentedJoinLeftComparison X Y Z).hom =
      augmentedJoinBifunctor.map (augmentedJoinInr X' Y' PUnit.unit ×ₘ 𝟙 Z') := by
    change _ ≫ augmentedJoinBifunctor.map ((terminalAugmentationJoinIso X Y).hom ×ₘ 𝟙 Z') = _
    rw [← Functor.map_comp, prod_comp, Category.id_comp, terminalAugmentation_map_inr]
  have hright : augmentedJoinInr X' W PUnit.unit ≫ (augmentedJoinRightComparison X Y Z).inv =
      q.inv ≫ augmentedJoinInr X' (terminalAugmentation.obj (simplicialJoin Y Z)) PUnit.unit := by
    change augmentedJoinInr X' W PUnit.unit ≫ augmentedJoinBifunctor.map (𝟙 X' ×ₘ q.inv) = _
    exact augmentedJoinInr_naturality_right q.inv (X := X') PUnit.unit
  have hinv : restriction.map q.inv = 𝟙 _ := by
    have heq := (restriction.mapIso q).inv_hom_id
    change restriction.map q.inv ≫ restriction.map q.hom = 𝟙 _ at heq
    rw [restrict_terminalAugmentationJoinIso_hom] at heq
    exact (Category.comp_id _).symm.trans heq
  rw [← restrict_augmentedJoinInr X (simplicialJoin Y Z)]
  change restriction.map (augmentedJoinBifunctor.map
      (terminalAugmentation.map (simplicialJoinInr X Y) ×ₘ terminalAugmentation.map (𝟙 Z))) ≫
    restriction.map ((augmentedJoinLeftComparison X Y Z).hom ≫
      (augmentedJoinAssociator X' Y' Z').hom ≫ (augmentedJoinRightComparison X Y Z).inv) = _
  rw [terminalAugmentation.map_id, ← restriction.map_comp, ← Category.assoc, hleft,
    ← Category.assoc, augmentedJoinMapInr_comp_associator X' Y' Z', hright, restriction.map_comp,
    hinv, Category.id_comp]


set_option backward.isDefEq.respectTransparency false in
/-- Reassociation preserves the inclusion of the first and last blocks. -/
theorem simplicialJoinMapInl_comp_associator (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫
        (simplicialJoinAssociator X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) := by
  let X' := terminalAugmentation.obj X
  let Y' := terminalAugmentation.obj Y
  let Z' := terminalAugmentation.obj Z
  have hleft : augmentedJoinBifunctor.map
      (terminalAugmentation.map (simplicialJoinInl X Y) ×ₘ 𝟙 Z') ≫
        (augmentedJoinLeftComparison X Y Z).hom =
      augmentedJoinBifunctor.map (augmentedJoinInl X' Y' PUnit.unit ×ₘ 𝟙 Z') := by
    change _ ≫ augmentedJoinBifunctor.map ((terminalAugmentationJoinIso X Y).hom ×ₘ 𝟙 Z') = _
    rw [← Functor.map_comp, prod_comp, Category.id_comp, terminalAugmentation_map_inl]
  have hright : augmentedJoinBifunctor.map (𝟙 X' ×ₘ augmentedJoinInr Y' Z' PUnit.unit) ≫
      (augmentedJoinRightComparison X Y Z).inv =
      augmentedJoinBifunctor.map (𝟙 X' ×ₘ terminalAugmentation.map (simplicialJoinInr Y Z)) := by
    change _ ≫ augmentedJoinBifunctor.map (𝟙 X' ×ₘ (terminalAugmentationJoinIso Y Z).inv) = _
    rw [← Functor.map_comp, prod_comp, Category.id_comp, ← terminalAugmentation_map_inr,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change restriction.map (augmentedJoinBifunctor.map
      (terminalAugmentation.map (simplicialJoinInl X Y) ×ₘ terminalAugmentation.map (𝟙 Z))) ≫
    restriction.map ((augmentedJoinLeftComparison X Y Z).hom ≫
      (augmentedJoinAssociator X' Y' Z').hom ≫ (augmentedJoinRightComparison X Y Z).inv) =
    restriction.map (augmentedJoinBifunctor.map
      (terminalAugmentation.map (𝟙 X) ×ₘ terminalAugmentation.map (simplicialJoinInr Y Z)))
  rw [terminalAugmentation.map_id, terminalAugmentation.map_id, ← restriction.map_comp,
    ← Category.assoc, hleft, ← Category.assoc, augmentedJoinMapInl_comp_associator X' Y' Z', hright]


end

end LeanFormalizations.Quasicategories
