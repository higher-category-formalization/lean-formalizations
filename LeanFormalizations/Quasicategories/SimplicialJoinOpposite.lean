module

public import LeanFormalizations.Quasicategories.AugmentedJoinReversal
public import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The simplicial opposite of a join

The actual opposite of a join is the join of the two opposites with the
factors exchanged. The comparison respects the canonical join inclusions.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

noncomputable section

local notation "R" => AugmentedSimplexCategory.rev.op
local notation "S" => augmentedOrdinalSum
local notation "AOrd" => AugmentedSimplexCategoryᵒᵖ
local notation "incl" => AugmentedSimplexCategory.inclusion.op

private def terminalAugmentationOpIso (X : SSet.{u}) :
    terminalAugmentation.obj X.op ≅ R ⋙ terminalAugmentation.obj X :=
  NatIso.ofComponents (fun d ↦ by rcases d with ⟨d⟩; cases d <;> exact Iso.refl _) (by
    rintro ⟨d⟩ ⟨e⟩ f
    cases d with
    | star =>
      cases e with
      | star => rfl
      | of e => exact (WithInitial.false_of_to_star f.unop).elim
    | of d =>
      cases e with
      | star => rfl
      | of e => rfl)

private abbrev T (X : SSet.{u}) := terminalAugmentation.obj X

private def ordinaryJoinReverseAugIso (X Y : SSet.{u}) :
    R ⋙ augmentedJoinBifunctor.obj (T X, T Y) ≅ augmentedJoinBifunctor.obj (T Y.op, T X.op) :=
  augmentedJoinReverseIso (T X) (T Y) ≪≫
    augmentedJoinBifunctor.mapIso ((terminalAugmentationOpIso Y).symm.prod
      (terminalAugmentationOpIso X).symm)

/-- The opposite of the actual simplicial join is the join of the two
opposites in exchanged order. -/
def simplicialJoinOpIso (X Y : SSet.{u}) :
    (simplicialJoin X Y).op ≅ simplicialJoin Y.op X.op :=
  Functor.isoWhiskerLeft incl (ordinaryJoinReverseAugIso X Y)

private theorem ordinaryJoinReverseAugIso_unit (X Y : SSet.{u}) (d e : AOrd)
    (y : (T Y.op).obj d) (x : (T X.op).obj e) :
    (ordinaryJoinReverseAugIso X Y).hom.app ((S).obj (d, e))
      (((S).lan.obj (T X ⊠ T Y)).map (revTensorIso d.unop e.unop).hom.op
        (((S).lanUnit.app (T X ⊠ T Y)).app ((R).obj e, (R).obj d)
          ((terminalAugmentationOpIso X).hom.app e x, (terminalAugmentationOpIso Y).hom.app d y))) =
      ((S).lanUnit.app (T Y.op ⊠ T X.op)).app (d, e) (y, x) := by
  let a := terminalAugmentationOpIso Y
  let b := terminalAugmentationOpIso X
  let m := (externalProductBifunctor AOrd AOrd (Type u)).map (a.inv ×ₘ b.inv)
  let z := (a.hom.app d y, b.hom.app e x)
  have hz : m.app (d, e) z = (y, x) := by
    change (a.inv.app d (a.hom.app d y), b.inv.app e (b.hom.app e x)) = (y, x)
    simp only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id,
      NatTrans.id_app, ConcreteCategory.id_apply]
  have h := augmentedJoinReverseIso_app_unit (T X) (T Y) d e z.1 z.2
  have hn := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app ((S).lanUnit.naturality m) (d, e)) z
  exact (congrArg (fun v ↦ ((S).lan.map m).app ((S).obj (d, e)) v) h).trans
    (hn.symm.trans (congrArg (fun v ↦ ((S).lanUnit.app (T Y.op ⊠ T X.op)).app (d, e) v) hz))

private theorem revTensorIso_star_left_hom (x : SimplexCategory) :
    (revTensorIso .star (.of x)).hom = 𝟙 (WithInitial.of x) := by
  let t : WithInitial.of x ⟶ WithInitial.of x := (revTensorIso .star (.of x)).hom
  have h := revTensorIso_inr .star (.of x)
  change AugmentedSimplexCategory.rev.map (𝟙 (WithInitial.of x)) ≫ t = 𝟙 (WithInitial.of x) at h
  have hi : AugmentedSimplexCategory.rev.map (𝟙 (WithInitial.of x)) = 𝟙 (WithInitial.of x) :=
    AugmentedSimplexCategory.rev.map_id _
  exact (Category.id_comp t).symm.trans
    ((congrArg (fun v : WithInitial.of x ⟶ WithInitial.of x ↦ v ≫ t) hi).symm.trans h)

private theorem revTensorIso_star_right_hom (x : SimplexCategory) :
    (revTensorIso (.of x) .star).hom = 𝟙 (WithInitial.of x) := by
  let t : WithInitial.of x ⟶ WithInitial.of x := (revTensorIso (.of x) .star).hom
  have h := revTensorIso_inl (.of x) .star
  change AugmentedSimplexCategory.rev.map (𝟙 (WithInitial.of x)) ≫ t = 𝟙 (WithInitial.of x) at h
  have hi : AugmentedSimplexCategory.rev.map (𝟙 (WithInitial.of x)) = 𝟙 (WithInitial.of x) :=
    AugmentedSimplexCategory.rev.map_id _
  exact (Category.id_comp t).symm.trans
    ((congrArg (fun v : WithInitial.of x ⟶ WithInitial.of x ↦ v ≫ t) hi).symm.trans h)

/-- The opposite of the left inclusion becomes the right inclusion. -/
theorem simplicialJoinOpIso_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInl X Y) ≫ (simplicialJoinOpIso X Y).hom =
      simplicialJoinInr Y.op X.op := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  let D : AOrd := op (WithInitial.of d)
  let E : AOrd := op WithInitial.star
  let J := (S).lan.obj (T X ⊠ T Y)
  let k : D ⟶ D := (revTensorIso .star (.of d)).hom.op
  let z : J.obj D := ((S).lanUnit.app (T X ⊠ T Y)).app (D, E) (x, PUnit.unit)
  have h := ordinaryJoinReverseAugIso_unit X Y E D PUnit.unit x
  change (ordinaryJoinReverseAugIso X Y).hom.app D (J.map k z) =
    ((S).lanUnit.app (T Y.op ⊠ T X.op)).app (E, D) (PUnit.unit, x) at h
  have hk : k = 𝟙 D := congrArg Quiver.Hom.op (revTensorIso_star_left_hom d)
  rw [hk, J.map_id, ConcreteCategory.id_apply] at h
  exact h

/-- The opposite of the right inclusion becomes the left inclusion. -/
theorem simplicialJoinOpIso_inr (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr X Y) ≫ (simplicialJoinOpIso X Y).hom =
      simplicialJoinInl Y.op X.op := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro y
  let D : AOrd := op (WithInitial.of d)
  let E : AOrd := op WithInitial.star
  let J := (S).lan.obj (T X ⊠ T Y)
  let k : D ⟶ D := (revTensorIso (.of d) .star).hom.op
  let z : J.obj D := ((S).lanUnit.app (T X ⊠ T Y)).app (E, D) (PUnit.unit, y)
  have h := ordinaryJoinReverseAugIso_unit X Y D E y PUnit.unit
  change (ordinaryJoinReverseAugIso X Y).hom.app D (J.map k z) =
    ((S).lanUnit.app (T Y.op ⊠ T X.op)).app (D, E) (y, PUnit.unit) at h
  have hk : k = 𝟙 D := congrArg Quiver.Hom.op (revTensorIso_star_right_hom d)
  rw [hk, J.map_id, ConcreteCategory.id_apply] at h
  exact h

private theorem terminalAugmentationOpIso_inv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    Functor.whiskerLeft R (terminalAugmentation.map f) ≫ (terminalAugmentationOpIso Y).inv =
      (terminalAugmentationOpIso X).inv ≫ terminalAugmentation.map (SSet.opFunctor.map f) := by
  apply NatTrans.ext
  funext d
  rcases d with ⟨d⟩
  cases d <;> rfl

private theorem ordinaryJoinReverseAugIso_naturality {X X' Y Y' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    Functor.whiskerLeft R (augmentedJoinBifunctor.map
        (terminalAugmentation.map f ×ₘ terminalAugmentation.map g)) ≫
      (ordinaryJoinReverseAugIso X' Y').hom =
    (ordinaryJoinReverseAugIso X Y).hom ≫ augmentedJoinBifunctor.map
      (terminalAugmentation.map (SSet.opFunctor.map g) ×ₘ terminalAugmentation.map (SSet.opFunctor.map f)) := by
  let m := Functor.whiskerLeft R (terminalAugmentation.map g) ×ₘ
    Functor.whiskerLeft R (terminalAugmentation.map f)
  let n := terminalAugmentation.map (SSet.opFunctor.map g) ×ₘ
    terminalAugmentation.map (SSet.opFunctor.map f)
  let a := (terminalAugmentationOpIso Y).symm.prod (terminalAugmentationOpIso X).symm
  let b := (terminalAugmentationOpIso Y').symm.prod (terminalAugmentationOpIso X').symm
  have h : m ≫ b.hom = a.hom ≫ n :=
    Prod.ext (terminalAugmentationOpIso_inv_naturality g) (terminalAugmentationOpIso_inv_naturality f)
  have hm : augmentedJoinBifunctor.map m ≫ (augmentedJoinBifunctor.mapIso b).hom =
      (augmentedJoinBifunctor.mapIso a).hom ≫ augmentedJoinBifunctor.map n := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp]
    exact congrArg augmentedJoinBifunctor.map h
  let i : R ⋙ augmentedJoinBifunctor.obj (T X, T Y) ⟶ augmentedJoinBifunctor.obj (R ⋙ T Y, R ⋙ T X) :=
    (augmentedJoinReverseIso (T X) (T Y)).hom
  let i' : R ⋙ augmentedJoinBifunctor.obj (T X', T Y') ⟶ augmentedJoinBifunctor.obj (R ⋙ T Y', R ⋙ T X') :=
    (augmentedJoinReverseIso (T X') (T Y')).hom
  let j := Functor.whiskerLeft R (augmentedJoinBifunctor.map (terminalAugmentation.map f ×ₘ terminalAugmentation.map g))
  have hi : j ≫ i' = i ≫ augmentedJoinBifunctor.map m :=
    augmentedJoinReverseIso_naturality (terminalAugmentation.map f) (terminalAugmentation.map g)
  change j ≫ (i' ≫ (augmentedJoinBifunctor.mapIso b).hom) =
    (i ≫ (augmentedJoinBifunctor.mapIso a).hom) ≫ augmentedJoinBifunctor.map n
  rw [← Category.assoc, hi, Category.assoc, hm, ← Category.assoc]

/-- The comparison is natural in both simplicial sets. -/
theorem simplicialJoinOpIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫ (simplicialJoinOpIso X' Y').hom =
      (simplicialJoinOpIso X Y).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) :=
  congrArg (Functor.whiskerLeft incl) (ordinaryJoinReverseAugIso_naturality f g)

end

end LeanFormalizations.Quasicategories
