module

public import LeanFormalizations.Quasicategories.AugmentedOrdinalJoinReversal
public import LeanFormalizations.Quasicategories.SimplicialJoin

/-!
# Reversal of the augmented simplicial join

The augmented ordinal comparison transports the join's defining left Kan
extension along reversal. The external product is exchanged at the same time.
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
local notation "Swap" => CategoryTheory.Prod.swap AOrd AOrd

private abbrev reversePair : AOrd × AOrd ⥤ AOrd × AOrd := (R).prod R ⋙ Swap

private def reverseOrdinalSumIso : reversePair ⋙ S ≅ S ⋙ R :=
  NatIso.ofComponents (fun p ↦ (revTensorIso p.1.unop p.2.unop).op) (by
    intro p q f
    apply Quiver.Hom.unop_inj
    exact (revTensorIso_naturality f.1.unop f.2.unop).symm)

private def reverseExternalProductIso (X Y : AugmentedSSet.{u}) :
    (R ⋙ Y) ⊠ (R ⋙ X) ≅ reversePair ⋙ X ⊠ Y :=
  NatIso.ofComponents (fun p ↦ β_ ((R ⋙ Y).obj p.1) ((R ⋙ X).obj p.2))
    (by intro p q f; rfl)

/-- The transported join unit evaluates the original join at the reversed pair
and then compares the two augmented ordinal sums. -/
def augmentedJoinReverseUnit (X Y : AugmentedSSet.{u}) :
    (R ⋙ Y) ⊠ (R ⋙ X) ⟶ S ⋙ (R ⋙ (S).lan.obj (X ⊠ Y)) :=
  (reverseExternalProductIso X Y).hom ≫ Functor.whiskerLeft reversePair ((S).lanUnit.app (X ⊠ Y)) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight reverseOrdinalSumIso.hom
      ((S).lan.obj (X ⊠ Y)) ≫ (Functor.associator _ _ _).hom

private theorem isLeftKanExtension_augmentedJoinReverseUnit (X Y : AugmentedSSet.{u}) :
    (R ⋙ (S).lan.obj (X ⊠ Y)).IsLeftKanExtension (augmentedJoinReverseUnit X Y) := by
  let : AugmentedSimplexCategory.rev.IsEquivalence :=
    Functor.IsEquivalence.mk' AugmentedSimplexCategory.rev revCompRevIso.symm revCompRevIso
  let : ((R).prod R).IsEquivalence :=
    ((Functor.asEquivalence R).prod (Functor.asEquivalence R)).isEquivalence_functor
  exact (Functor.isLeftKanExtension_iff_precomp_equivalence
    (augmentedJoinReverseUnit X Y) ((S).lanUnit.app (X ⊠ Y)) reverseOrdinalSumIso
    (reverseExternalProductIso X Y) (Iso.refl _) (by
      simp only [augmentedJoinReverseUnit, Iso.refl_hom, Functor.whiskerLeft_id', Category.comp_id])).1
    (inferInstanceAs (((S).lan.obj (X ⊠ Y)).IsLeftKanExtension ((S).lanUnit.app (X ⊠ Y))))

/-- The reversal of the augmented join is the join of the two reversed
augmented simplicial sets in exchanged order. -/
def augmentedJoinReverseIso (X Y : AugmentedSSet.{u}) :
    R ⋙ (S).lan.obj (X ⊠ Y) ≅ augmentedJoinBifunctor.obj (R ⋙ Y, R ⋙ X) := by
  change R ⋙ (S).lan.obj (X ⊠ Y) ≅ (S).lan.obj ((R ⋙ Y) ⊠ (R ⋙ X))
  let : (R ⋙ (S).lan.obj (X ⊠ Y)).IsLeftKanExtension (augmentedJoinReverseUnit X Y) :=
    isLeftKanExtension_augmentedJoinReverseUnit X Y
  exact Functor.leftKanExtensionUnique _ (augmentedJoinReverseUnit X Y) _
    ((S).lanUnit.app ((R ⋙ Y) ⊠ (R ⋙ X)))

/-- The reversal comparison is the unique map commuting with the join units. -/
theorem augmentedJoinReverseIso_fac (X Y : AugmentedSSet.{u}) :
    augmentedJoinReverseUnit X Y ≫ Functor.whiskerLeft S (augmentedJoinReverseIso X Y).hom =
      (S).lanUnit.app ((R ⋙ Y) ⊠ (R ⋙ X)) := by
  let : (R ⋙ (S).lan.obj (X ⊠ Y)).IsLeftKanExtension (augmentedJoinReverseUnit X Y) :=
    isLeftKanExtension_augmentedJoinReverseUnit X Y
  change augmentedJoinReverseUnit X Y ≫ Functor.whiskerLeft S
    (Functor.leftKanExtensionUnique _ (augmentedJoinReverseUnit X Y) _
      ((S).lanUnit.app ((R ⋙ Y) ⊠ (R ⋙ X)))).hom = _
  simp

/-- On the source of the Kan extension unit, the comparison exchanges the
two coordinates and applies the ordinal-sum reversal to the original unit. -/
theorem augmentedJoinReverseIso_app_unit (X Y : AugmentedSSet.{u}) (d e : AOrd)
    (y : Y.obj ((R).obj d)) (x : X.obj ((R).obj e)) :
    (augmentedJoinReverseIso X Y).hom.app ((S).obj (d, e))
      (((S).lan.obj (X ⊠ Y)).map (revTensorIso d.unop e.unop).hom.op
        (((S).lanUnit.app (X ⊠ Y)).app ((R).obj e, (R).obj d) (x, y))) =
      ((S).lanUnit.app ((R ⋙ Y) ⊠ (R ⋙ X))).app (d, e) (y, x) :=
  ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (augmentedJoinReverseIso_fac X Y) (d, e)) (y, x)

private theorem augmentedJoinReverseUnit_naturality {X X' Y Y' : AugmentedSSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (externalProductBifunctor AOrd AOrd (Type u)).map
        (Functor.whiskerLeft R g ×ₘ Functor.whiskerLeft R f) ≫ augmentedJoinReverseUnit X' Y' =
      augmentedJoinReverseUnit X Y ≫ Functor.whiskerLeft S
        (Functor.whiskerLeft R (augmentedJoinBifunctor.map (f ×ₘ g))) := by
  apply NatTrans.ext
  funext p
  apply ConcreteCategory.hom_ext
  rintro ⟨y, x⟩
  let d := reversePair.obj p
  let e := (reverseOrdinalSumIso.hom.app p)
  let m := (externalProductBifunctor AOrd AOrd (Type u)).map (f ×ₘ g)
  let a := ((S).lanUnit.app (X ⊠ Y)).app d (x, y)
  let b := ((S).lanUnit.app (X' ⊠ Y')).app d (f.app d.1 x, g.app d.2 y)
  have h₁ : b = ((S).lan.map m).app ((S).obj d) a :=
    ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app ((S).lanUnit.naturality m) d) (x, y)
  have h₂ : (augmentedJoinBifunctor.obj (X', Y')).map e
        (((S).lan.map m).app ((S).obj d) a) =
      ((S).lan.map m).app ((R).obj ((S).obj p)) ((augmentedJoinBifunctor.obj (X, Y)).map e a) :=
    (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (((S).lan.map m).naturality e) a).symm
  exact (congrArg (fun v ↦ (augmentedJoinBifunctor.obj (X', Y')).map e v) h₁).trans h₂

/-- The augmented join comparison is natural in both presheaves. -/
theorem augmentedJoinReverseIso_naturality {X X' Y Y' : AugmentedSSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    Functor.whiskerLeft R (augmentedJoinBifunctor.map (f ×ₘ g)) ≫ (augmentedJoinReverseIso X' Y').hom =
      (augmentedJoinReverseIso X Y).hom ≫ augmentedJoinBifunctor.map
        (Functor.whiskerLeft R g ×ₘ Functor.whiskerLeft R f) := by
  let : (R ⋙ (S).lan.obj (X ⊠ Y)).IsLeftKanExtension (augmentedJoinReverseUnit X Y) :=
    isLeftKanExtension_augmentedJoinReverseUnit X Y
  let m := (S).lan.map ((externalProductBifunctor AOrd AOrd (Type u)).map (f ×ₘ g))
  let r := (externalProductBifunctor AOrd AOrd (Type u)).map
    (Functor.whiskerLeft R g ×ₘ Functor.whiskerLeft R f)
  let h : R ⋙ (S).lan.obj (X ⊠ Y) ⟶ (S).lan.obj ((R ⋙ Y) ⊠ (R ⋙ X)) :=
    (augmentedJoinReverseIso X Y).hom
  let h' : R ⋙ (S).lan.obj (X' ⊠ Y') ⟶ (S).lan.obj ((R ⋙ Y') ⊠ (R ⋙ X')) :=
    (augmentedJoinReverseIso X' Y').hom
  apply Functor.hom_ext_of_isLeftKanExtension _ (augmentedJoinReverseUnit X Y)
  change augmentedJoinReverseUnit X Y ≫ Functor.whiskerLeft S (Functor.whiskerLeft R m ≫ h') =
    augmentedJoinReverseUnit X Y ≫ Functor.whiskerLeft S (h ≫ (S).lan.map r)
  have hn : r ≫ augmentedJoinReverseUnit X' Y' =
      augmentedJoinReverseUnit X Y ≫ Functor.whiskerLeft S (Functor.whiskerLeft R m) :=
    augmentedJoinReverseUnit_naturality f g
  have hf : augmentedJoinReverseUnit X Y ≫ Functor.whiskerLeft S h = (S).lanUnit.app _ :=
    augmentedJoinReverseIso_fac X Y
  have hf' : augmentedJoinReverseUnit X' Y' ≫ Functor.whiskerLeft S h' = (S).lanUnit.app _ :=
    augmentedJoinReverseIso_fac X' Y'
  simp only [Functor.whiskerLeft_comp]
  rw [← Category.assoc, ← hn, Category.assoc, hf', ← Category.assoc, hf]
  exact (S).lanUnit.naturality r

end

end LeanFormalizations.Quasicategories
