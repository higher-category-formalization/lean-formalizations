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

local notation "ε" => (𝟙_ AugmentedSimplexCategoryᵒᵖ)
local notation "joinUnit" => augmentedOrdinalSum.lanUnit

/-- Insert an augmented simplicial set as the left block of a join, using a
chosen value of the right input at the empty ordinal. -/
@[expose] def augmentedJoinInl (X Y : AugmentedSSet.{u}) (y : Y.obj ε) :
    X ⟶ augmentedJoinBifunctor.obj (X, Y) where
  app d := ↾fun x ↦
    (augmentedJoinBifunctor.obj (X, Y)).map (ρ_ d).hom
      (((joinUnit).app (X ⊠ Y)).app (d, ε) (x, y))
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro x
    let J := augmentedJoinBifunctor.obj (X, Y)
    let η := (joinUnit).app (X ⊠ Y)
    have hu := types_congr_hom (η.naturality (f ×ₘ 𝟙 ε)) (x, y)
    change η.app (e, ε) (X.map f x, Y.map (𝟙 ε) y) =
      J.map (f ▷ ε) (η.app (d, ε) (x, y)) at hu
    rw [show Y.map (𝟙 ε) y = y from types_congr_hom (Y.map_id ε) y] at hu
    have hm : J.map (f ▷ ε) ≫ J.map (ρ_ e).hom =
        J.map (ρ_ d).hom ≫ J.map f := by
      rw [← J.map_comp, rightUnitor_naturality, J.map_comp]
    exact (congrArg (J.map (ρ_ e).hom) hu).trans
      (types_congr_hom hm (η.app (d, ε) (x, y)))

/-- The augmented left inclusion is natural in its left input. -/
theorem augmentedJoinInl_naturality_left {X X' Y : AugmentedSSet.{u}}
    (f : X ⟶ X') (y : Y.obj ε) :
    augmentedJoinInl X Y y ≫ augmentedJoinBifunctor.map (f ×ₘ 𝟙 Y) =
      f ≫ augmentedJoinInl X' Y y := by
  rw [← augmentedJoinDayMap]
  ext d x
  let t := DayConvolution.map f (𝟙 Y)
  let v := (DayConvolution.unit X Y).app (d, ε) (x, y)
  let J := augmentedJoinBifunctor.obj (X, Y)
  let J' := augmentedJoinBifunctor.obj (X', Y)
  have hu : t.app (d ⊗ ε) v = (DayConvolution.unit X' Y).app (d, ε) (f.app d x, y) :=
    types_congr_hom (DayConvolution.unit_app_map_app f (𝟙 Y) d ε) (x, y)
  change t.app d (J.map (ρ_ d).hom v) =
    J'.map (ρ_ d).hom ((DayConvolution.unit X' Y).app (d, ε) (f.app d x, y))
  exact (types_congr_hom (t.naturality (ρ_ d).hom) v).trans
    (congrArg (J'.map (ρ_ d).hom) hu)

/-- Reassociation carries the left inclusion to the join of the identity
of the first input and the left inclusion of the second input. -/
theorem augmentedJoinInl_comp_associator (X Y Z : AugmentedSSet.{u}) (z : Z.obj ε) :
    augmentedJoinInl (augmentedJoinBifunctor.obj (X, Y)) Z z ≫
        (augmentedJoinAssociator X Y Z).hom =
      augmentedJoinBifunctor.map (𝟙 X ×ₘ augmentedJoinInl Y Z z) := by
  let J := augmentedJoinBifunctor.obj (X, Y)
  let α := (augmentedJoinAssociator X Y Z).hom
  let η := (joinUnit).app (X ⊠ Y)
  let := (augmentedJoinIsPointwiseLeftKanExtension X Y).isLeftKanExtension
  apply Functor.hom_ext_of_isLeftKanExtension _ η
  apply NatTrans.ext
  funext p
  obtain ⟨a, b⟩ := p
  change (DayConvolution.unit X Y).app (a, b) ≫
      (augmentedJoinInl J Z z).app (a ⊗ b) ≫ α.app (a ⊗ b) =
    (DayConvolution.unit X Y).app (a, b) ≫
      (augmentedJoinBifunctor.map (𝟙 X ×ₘ augmentedJoinInl Y Z z)).app (a ⊗ b)
  rw [← augmentedJoinDayMap, DayConvolution.unit_app_map_app]
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  change α.app (a ⊗ b) ((augmentedJoinInl J Z z).app (a ⊗ b) (η.app (a, b) (x, y))) =
    (DayConvolution.unit X (augmentedJoinBifunctor.obj (Y, Z))).app (a, b)
      (x, (augmentedJoinInl Y Z z).app b y)
  let W := augmentedJoinBifunctor.obj (Y, Z)
  let L := augmentedJoinBifunctor.obj (J, Z)
  let R := augmentedJoinBifunctor.obj (X, W)
  let y' := (DayConvolution.unit Y Z).app (b, ε) (y, z)
  let l := (DayConvolution.unit J Z).app (a ⊗ b, ε) (η.app (a, b) (x, y), z)
  let r := (DayConvolution.unit X W).app (a, b ⊗ ε) (x, y')
  change α.app (a ⊗ b) (L.map (ρ_ (a ⊗ b)).hom l) =
    (DayConvolution.unit X W).app (a, b) (x, W.map (ρ_ b).hom y')
  have ha : α.app ((a ⊗ b) ⊗ ε) l = R.map (α_ a b ε).inv r :=
    types_congr_hom (DayConvolution.associator_hom_unit_unit X Y Z a b ε)
      ((x, y), z)
  have hc : (α_ a b ε).inv ≫ (ρ_ (a ⊗ b)).hom = a ◁ (ρ_ b).hom := by
    monoidal_coherence
  have hu := types_congr_hom ((DayConvolution.unit X W).naturality
    (𝟙 a ×ₘ (ρ_ b).hom)) (x, y')
  change (DayConvolution.unit X W).app (a, b) (X.map (𝟙 a) x, W.map (ρ_ b).hom y') =
    R.map (a ◁ (ρ_ b).hom) r at hu
  rw [show X.map (𝟙 a) x = x from types_congr_hom (X.map_id a) x] at hu
  have hm : R.map (α_ a b ε).inv ≫ R.map (ρ_ (a ⊗ b)).hom =
      R.map (a ◁ (ρ_ b).hom) := by
    rw [← R.map_comp, hc]
  calc
    _ = R.map (ρ_ (a ⊗ b)).hom (α.app ((a ⊗ b) ⊗ ε) l) :=
      types_congr_hom (α.naturality (ρ_ (a ⊗ b)).hom) l
    _ = R.map (ρ_ (a ⊗ b)).hom (R.map (α_ a b ε).inv r) := congrArg _ ha
    _ = R.map (a ◁ (ρ_ b).hom) r := types_congr_hom hm r
    _ = _ := hu.symm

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
