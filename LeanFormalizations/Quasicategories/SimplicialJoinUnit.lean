module

public import LeanFormalizations.Quasicategories.SimplicialJoin

import Mathlib.CategoryTheory.Monoidal.DayConvolution
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# The simplicial join unit and the augmented associator

The augmentation of the initial simplicial set is singleton at the empty ordinal
and initial everywhere else. This identifies it as the unit for the augmented
Day convolution. The Kan extension unit then identifies the unitors with the
canonical inclusions in the simplicial join of HTT §1.2.8. The same pointwise
Kan structure supplies the natural associator of augmented joins.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev emptyAugmentation : AugmentedSSet.{u} :=
  terminalAugmentation.obj (⊥_ SSet.{u})

private abbrev emptyOrdinalFunctor :=
  Functor.fromPUnit.{0} (𝟙_ AugmentedSimplexCategoryᵒᵖ)

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible]
private def dayUnitEmptyAugmentation : DayConvolutionUnit emptyAugmentation.{u} where
  can := 𝟙 (PUnit : Type u)
  isPointwiseLeftKanExtensionCan := by
    rintro ⟨d⟩
    cases d with
    | of d =>
      have h : IsInitial (emptyAugmentation.{u}.obj (op (WithInitial.of d))) :=
        IsInitial.isInitialObj ((evaluation _ (Type u)).obj (op d)) _ initialIsInitial
      refine ⟨fun s ↦ h.to s.pt, ?_, fun s m _ ↦ h.hom_ext m (h.to s.pt)⟩
      intro s j
      exact (WithInitial.false_of_to_star j.hom.unop).elim
    | star =>
      let unit := op (WithInitial.star : AugmentedSimplexCategory)
      let p : CostructuredArrow emptyOrdinalFunctor unit :=
        CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) (𝟙 unit)
      have toP (j : CostructuredArrow emptyOrdinalFunctor unit) : j ⟶ p :=
        CostructuredArrow.homMk (eqToHom (Subsingleton.elim j.left p.left))
          (Subsingleton.elim _ _)
      refine ⟨fun s ↦ s.ι.app p, ?_, ?_⟩
      · intro s j
        have h := s.ι.naturality (toP j)
        change (_ : (PUnit : Type u) ⟶ PUnit) ≫ s.ι.app p = s.ι.app j at h
        exact h
      · intro s m hm
        have h := hm p
        change (𝟙 (PUnit : Type u) ≫ emptyAugmentation.{u}.map (𝟙 unit)) ≫ m = _ at h
        rw [CategoryTheory.Functor.map_id] at h
        change (𝟙 (PUnit : Type u) ≫ 𝟙 (PUnit : Type u)) ≫ m = _ at h
        have e : (𝟙 (PUnit : Type u)) ≫ 𝟙 (PUnit : Type u) = 𝟙 (PUnit : Type u) :=
          Category.id_comp _
        rw [e] at h
        exact (Category.id_comp m).symm.trans h

@[instance_reducible]
private def augmentedJoinDayConvolution (X Y : AugmentedSSet.{u}) : DayConvolution X Y where
  convolution := augmentedJoinBifunctor.obj (X, Y)
  unit := augmentedOrdinalSum.lanUnit.app (X ⊠ Y)
  isPointwiseLeftKanExtensionUnit := augmentedJoinIsPointwiseLeftKanExtension X Y

section Associativity

attribute [local instance] augmentedJoinDayConvolution

private theorem preservesJoinColimits_tensorRight (v : Type u) (d : AugmentedSimplexCategoryᵒᵖ) :
    PreservesColimitsOfShape (CostructuredArrow (tensor AugmentedSimplexCategoryᵒᵖ) d)
      (tensorRight v) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight v)

attribute [local instance] preservesJoinColimits_tensorRight

set_option backward.isDefEq.respectTransparency false in
private theorem augmentedJoinDayMap {X X' Y Y' : AugmentedSSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    DayConvolution.map f g = augmentedJoinBifunctor.map (f ×ₘ g) := by
  let := (augmentedJoinIsPointwiseLeftKanExtension X Y).isLeftKanExtension
  apply Functor.hom_ext_of_isLeftKanExtension _ (augmentedOrdinalSum.lanUnit.app (X ⊠ Y))
  apply NatTrans.ext
  funext p
  obtain ⟨x, y⟩ := p
  change (DayConvolution.unit X Y).app (x, y) ≫ (DayConvolution.map f g).app (x ⊗ y) =
    (DayConvolution.unit X Y).app (x, y) ≫
      (augmentedJoinBifunctor.map (f ×ₘ g)).app (x ⊗ y)
  rw [DayConvolution.unit_app_map_app]
  exact (NatTrans.congr_app (augmentedOrdinalSum.lanUnit.naturality
    ((externalProductBifunctor _ _ _).map (f ×ₘ g))) (x, y))

/-- The associator of the augmented simplicial join is the associator of its
pointwise Day convolution over ordinal sum. -/
def augmentedJoinAssociator (X Y Z : AugmentedSSet.{u}) :
    augmentedJoinBifunctor.obj (augmentedJoinBifunctor.obj (X, Y), Z) ≅
      augmentedJoinBifunctor.obj (X, augmentedJoinBifunctor.obj (Y, Z)) :=
  DayConvolution.associator X Y Z

/-- The augmented join associator is natural in all three factors for the
actual augmented simplicial join bifunctor. -/
theorem augmentedJoinAssociator_naturality {X X' Y Y' Z Z' : AugmentedSSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    augmentedJoinBifunctor.map ((augmentedJoinBifunctor.map (f ×ₘ g)) ×ₘ h) ≫
        (augmentedJoinAssociator X' Y' Z').hom =
      (augmentedJoinAssociator X Y Z).hom ≫
        augmentedJoinBifunctor.map (f ×ₘ (augmentedJoinBifunctor.map (g ×ₘ h))) := by
  simpa only [augmentedJoinDayMap, augmentedJoinAssociator] using
    (DayConvolution.associator_naturality f g h)

end Associativity

private theorem preservesColimitsOfShape_tensorRight (v : Type u) (d : AugmentedSimplexCategoryᵒᵖ) :
    PreservesColimitsOfShape (CostructuredArrow emptyOrdinalFunctor d) (tensorRight v) :=
  preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight v)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inclusion into the join with an empty right factor is an isomorphism. -/
theorem isIso_simplicialJoinInl_initial (X : SSet.{u}) :
    IsIso (simplicialJoinInl X (⊥_ SSet.{u})) := by
  let := dayUnitEmptyAugmentation.{u}
  let := augmentedJoinDayConvolution (terminalAugmentation.obj X) emptyAugmentation.{u}
  let := preservesColimitsOfShape_tensorRight.{u}
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨d⟩
  let e := DayConvolutionUnit.rightUnitor emptyAugmentation.{u} (terminalAugmentation.obj X)
  let k := op (WithInitial.of d : AugmentedSimplexCategory)
  let i := (simplicialJoinInl X (⊥_ SSet.{u})).app (op d)
  have eq : i ≫ e.hom.app k = 𝟙 (X.obj (op d)) := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := DayConvolutionUnit.rightUnitor_hom_unit_app
      emptyAugmentation.{u} (terminalAugmentation.obj X) k
    have hcan : (terminalAugmentation.obj X).obj k ◁ DayConvolutionUnit.can
        (F := emptyAugmentation.{u}) = 𝟙 _ := by
      change _ ◁ 𝟙 (PUnit : Type u) = 𝟙 _
      simp
    have hmap : (terminalAugmentation.obj X).map (ρ_ k).inv = 𝟙 (X.obj (op d)) := by
      change (terminalAugmentation.obj X).map (𝟙 k) = _
      exact CategoryTheory.Functor.map_id _ _
    rw [hcan, hmap] at h
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (x, PUnit.unit)
  have : IsIso (i ≫ e.hom.app k) := by
    rw [eq]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ i (e.hom.app k)
    (inferInstanceAs (IsIso (e.app k).hom)) inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- The canonical inclusion into the join with an empty left factor is an isomorphism. -/
theorem isIso_simplicialJoinInr_initial (X : SSet.{u}) :
    IsIso (simplicialJoinInr (⊥_ SSet.{u}) X) := by
  let := dayUnitEmptyAugmentation.{u}
  let := augmentedJoinDayConvolution emptyAugmentation.{u} (terminalAugmentation.obj X)
  let := preservesColimitsOfShape_tensorRight.{u}
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨d⟩
  let e := DayConvolutionUnit.leftUnitor emptyAugmentation.{u} (terminalAugmentation.obj X)
  let k := op (WithInitial.of d : AugmentedSimplexCategory)
  let i := (simplicialJoinInr (⊥_ SSet.{u}) X).app (op d)
  have eq : i ≫ e.hom.app k = 𝟙 (X.obj (op d)) := by
    apply ConcreteCategory.hom_ext
    intro x
    have h := DayConvolutionUnit.leftUnitor_hom_unit_app
      emptyAugmentation.{u} (terminalAugmentation.obj X) k
    have hcan : DayConvolutionUnit.can (F := emptyAugmentation.{u}) ▷
        (terminalAugmentation.obj X).obj k = 𝟙 _ := by
      change 𝟙 (PUnit : Type u) ▷ _ = 𝟙 _
      simp
    have hmap : (terminalAugmentation.obj X).map (λ_ k).inv = 𝟙 (X.obj (op d)) := by
      change (terminalAugmentation.obj X).map (𝟙 k) = _
      exact CategoryTheory.Functor.map_id _ _
    rw [hcan, hmap] at h
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (PUnit.unit, x)
  have : IsIso (i ≫ e.hom.app k) := by
    rw [eq]
    exact IsIso.id _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ i (e.hom.app k)
    (inferInstanceAs (IsIso (e.app k).hom)) inferInstance

example : IsIso ((simplicialJoinInl (Δ[1] : SSet.{u}) (⊥_ SSet.{u})).app (op ⦋1⦌)) := by
  have := isIso_simplicialJoinInl_initial (Δ[1] : SSet.{u})
  infer_instance

example : IsIso ((simplicialJoinInr (⊥_ SSet.{u}) (Δ[1] : SSet.{u})).app (op ⦋1⦌)) := by
  have := isIso_simplicialJoinInr_initial (Δ[1] : SSet.{u})
  infer_instance

end

end LeanFormalizations.Quasicategories
