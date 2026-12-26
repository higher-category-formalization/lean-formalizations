module

public import LeanFormalizations.Quasicategories.RelativeTargetComparison
import all LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
import all LeanFormalizations.Quasicategories.StrictRelativeExtensionFamilies

/-!
# Ordinary strict extensions from the strict extension space

The power by the simplicial tensor unit evaluates to the original enriched
category. This recovers actual enriched lifts, with their original object
function and both strict triangles, from points of the strict extension space.
A homotopy inverse of the actual target comparison therefore transfers
existence of ordinary strict extensions.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory
noncomputable section

variable {A B C D : SCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the actual powered hom at the unique simplex of the tensor unit. -/
def unitEvaluation (C : SCat.{u}) : EnrichedFunctor SSet.{u} (power (𝟙_ SSet.{u}) C) C where
  obj x := x
  map x y :=
    let H := (show C from x) ⟶[SSet] (show C from y)
    show (ihom (𝟙_ SSet.{u})).obj H ⟶ H from
      { app n := TypeCat.ofHom fun a ↦ atParam a (𝟙 n) PUnit.unit
        naturality := by
          intro n m f
          apply ConcreteCategory.hom_ext
          intro a
          change atParam a (f ≫ 𝟙 m) PUnit.unit = H.map f (atParam a (𝟙 n) PUnit.unit)
          have h := ConcreteCategory.congr_hom (a.naturality f (𝟙 n)) PUnit.unit
          change atParam a (𝟙 n ≫ f) PUnit.unit = H.map f (atParam a (𝟙 n) PUnit.unit) at h
          simpa only [Category.comp_id, Category.id_comp] using h }
  map_id _ := rfl
  map_comp _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a constant-powered functor recovers the original functor. -/
theorem constantPower_unitEvaluation (C : SCat.{u}) :
    (constantPower (𝟙_ SSet.{u}) C).comp SSet (unitEvaluation C) = EnrichedFunctor.id SSet C := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  change (x ⟶[SSet] y).map (𝟙 n) a = a
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Every hom family over the tensor unit is constant in that parameter. -/
theorem unitEvaluation_constantPower (C : SCat.{u}) :
    (unitEvaluation C).comp SSet (constantPower (𝟙_ SSet.{u}) C) =
      EnrichedFunctor.id SSet (power (𝟙_ SSet.{u}) C) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  apply Functor.functorHom_ext
  intro d q
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  let H := (show C from x) ⟶[SSet] (show C from y)
  change H.map q (atParam a (𝟙 n) PUnit.unit) = atParam a q PUnit.unit
  have h := ConcreteCategory.congr_hom (a.naturality q (𝟙 n)) PUnit.unit
  change atParam a (𝟙 n ≫ q) PUnit.unit = H.map q (atParam a (𝟙 n) PUnit.unit) at h
  simpa only [Category.id_comp] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation commutes with the original enriched target functor. -/
theorem powerMap_unitEvaluation (p : C ⟶ D) :
    (powerMap (𝟙_ SSet.{u}) p).comp SSet (unitEvaluation D) = (unitEvaluation C).comp SSet p := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

variable {j : A ⟶ B} {p : C ⟶ D} {φ : B → C}

/-- An ordinary enriched diagonal with the specified object function and both
original strict triangle equations. -/
@[ext] structure OrdinaryExtension (b : RelativeBoundary j p φ) where
  lift : B ⟶ C
  objects : lift.obj = φ
  source : j ≫ lift = b.old
  target : lift ≫ p = b.lower

set_option backward.isDefEq.respectTransparency false in
/-- Any ordinary strict extension determines a strict family constant in an
arbitrary simplicial parameter. -/
def ordinaryToFamily {b : RelativeBoundary j p φ} (a : OrdinaryExtension b) (K : SSet.{u}) :
    StrictFamily b K := by
  refine ⟨⟨a.lift ≫ constantPower K C, ?_⟩, ?_, ?_⟩
  · change (constantPower K C).obj ∘ a.lift.obj = φ
    have ho : (constantPower K C).obj = id := (represent (id : C → C) K (constantMap K (EnrichedFunctor.id SSet C) rfl)).property
    rw [ho]
    exact a.objects
  · change j ≫ a.lift ≫ constantPower K C = b.old ≫ constantPower K C
    rw [← Category.assoc, a.source]
  · change (a.lift ≫ constantPower K C) ≫ powerMap K p = b.lower ≫ constantPower K D
    have h : constantPower K C ≫ powerMap K p = p ≫ constantPower K D := constantPower_powerMap K p
    rw [Category.assoc, h, ← Category.assoc, a.target]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a unit-parameter strict family, retaining the original exact
object labels and both strict triangle equations. -/
def familyToOrdinary {b : RelativeBoundary j p φ} (F : StrictFamily b (𝟙_ SSet.{u})) :
    OrdinaryExtension b where
  lift := F.val.val ≫ unitEvaluation C
  objects := by
    change F.val.val.obj = φ
    exact F.val.property
  source := by
    have h := F.property.1
    change j ≫ F.val.val = b.old ≫ constantPower _ C at h
    have he : constantPower (𝟙_ SSet.{u}) C ≫ unitEvaluation C = 𝟙 C := constantPower_unitEvaluation C
    rw [← Category.assoc, h, Category.assoc, he, Category.comp_id]
  target := by
    have h := F.property.2
    change F.val.val ≫ powerMap (𝟙_ SSet.{u}) p = (show B ⟶ D from b.lower) ≫ constantPower (𝟙_ SSet.{u}) D at h
    have he : constantPower (𝟙_ SSet.{u}) D ≫ unitEvaluation D = 𝟙 D := constantPower_unitEvaluation D
    have hn : powerMap (𝟙_ SSet.{u}) p ≫ unitEvaluation D = unitEvaluation C ≫ p := powerMap_unitEvaluation p
    rw [Category.assoc, ← hn, ← Category.assoc, h, Category.assoc, he, Category.comp_id]

/-- Ordinary strict extensions are equivalent in existence to unit families. -/
theorem ordinaryExtension_nonempty_iff_unit (b : RelativeBoundary j p φ) :
    Nonempty (OrdinaryExtension b) ↔ Nonempty (StrictFamily b (𝟙_ SSet.{u})) :=
  ⟨fun ⟨a⟩ ↦ ⟨ordinaryToFamily a _⟩, fun ⟨F⟩ ↦ ⟨familyToOrdinary F⟩⟩

/-- A strict ordinary extension supplies a point of the actual extension space. -/
def ordinaryPoint {b : RelativeBoundary j p φ} (a : OrdinaryExtension b) :
    𝟙_ SSet.{u} ⟶ strictExtensionSpace b :=
  (strictExtensionEquiv b _).symm (ordinaryToFamily a _)

/-- A point of the actual extension space gives an ordinary strict extension. -/
def ordinaryOfPoint (b : RelativeBoundary j p φ) (z : 𝟙_ SSet.{u} ⟶ strictExtensionSpace b) :
    OrdinaryExtension b :=
  familyToOrdinary (strictExtensionEquiv b _ z)

set_option backward.isDefEq.respectTransparency false in
/-- Converting an ordinary strict extension to a point and evaluating recovers
its original enriched diagonal. -/
theorem ordinaryOfPoint_ordinaryPoint_lift {b : RelativeBoundary j p φ} (a : OrdinaryExtension b) :
    (ordinaryOfPoint b (ordinaryPoint a)).lift = a.lift := by
  change (strictExtensionEquiv b _ ((strictExtensionEquiv b _).symm (ordinaryToFamily a _))).val.val ≫
      unitEvaluation C = a.lift
  rw [Equiv.apply_symm_apply]
  change (a.lift ≫ constantPower (𝟙_ SSet.{u}) C) ≫ unitEvaluation C = a.lift
  have he : constantPower (𝟙_ SSet.{u}) C ≫ unitEvaluation C = 𝟙 C := constantPower_unitEvaluation C
  rw [Category.assoc, he, Category.comp_id]

/-- The two triangle proofs and the label proof are propositional, so the
original entire extension is recovered as well. -/
theorem ordinaryOfPoint_ordinaryPoint {b : RelativeBoundary j p φ} (a : OrdinaryExtension b) :
    ordinaryOfPoint b (ordinaryPoint a) = a :=
  OrdinaryExtension.ext (ordinaryOfPoint_ordinaryPoint_lift a)

set_option backward.isDefEq.respectTransparency false in
/-- Every point is recovered exactly from its ordinary strict extension. -/
theorem ordinaryPoint_ordinaryOfPoint (b : RelativeBoundary j p φ) (z : 𝟙_ SSet.{u} ⟶ strictExtensionSpace b) :
    ordinaryPoint (ordinaryOfPoint b z) = z := by
  apply (strictExtensionEquiv b _).injective
  change (strictExtensionEquiv b _ ((strictExtensionEquiv b _).symm
    (ordinaryToFamily (familyToOrdinary (strictExtensionEquiv b _ z)) _))) = _
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  let f : B ⟶ power (𝟙_ SSet.{u}) C := (strictExtensionEquiv b _ z).val.val
  change (f ≫ unitEvaluation C) ≫ constantPower (𝟙_ SSet.{u}) C = f
  have he : unitEvaluation C ≫ constantPower (𝟙_ SSet.{u}) C = 𝟙 (power (𝟙_ SSet.{u}) C) :=
    unitEvaluation_constantPower C
  rw [Category.assoc, he, Category.comp_id]

/-- The space of actual strict extensions is inhabited at a point precisely
when the original ordinary extension problem has a strict solution. -/
theorem ordinaryExtension_nonempty_iff_point (b : RelativeBoundary j p φ) :
    Nonempty (OrdinaryExtension b) ↔ Nonempty (𝟙_ SSet.{u} ⟶ strictExtensionSpace b) :=
  ⟨fun ⟨a⟩ ↦ ⟨ordinaryPoint a⟩, fun ⟨z⟩ ↦ ⟨ordinaryOfPoint b z⟩⟩

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p')
  (b : RelativeBoundary j p φ) (b' : RelativeBoundary j p' (u₀.obj ∘ φ))
  (ho : b'.old = b.old ≫ u₀) (hl : b'.lower = b.lower ≫ v₀)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the actual target comparison postcomposes the ordinary
diagonal by the original enriched target map. -/
theorem ordinaryOfPoint_targetMap (z : 𝟙_ SSet.{u} ⟶ strictExtensionSpace b) :
    (ordinaryOfPoint b' (z ≫ strictTargetMap w b b' ho hl)).lift =
      (ordinaryOfPoint b z).lift ≫ u₀ := by
  change (strictExtensionEquiv b' _ (z ≫ strictTargetMap w b b' ho hl)).val.val ≫ unitEvaluation C' =
    ((strictExtensionEquiv b _ z).val.val ≫ unitEvaluation C) ≫ u₀
  have h : (show B ⟶ power (𝟙_ SSet.{u}) C' from (strictExtensionEquiv b' _ (z ≫ strictTargetMap w b b' ho hl)).val.val) =
      (show B ⟶ power (𝟙_ SSet.{u}) C from (strictExtensionEquiv b _ z).val.val) ≫ powerMap (𝟙_ SSet.{u}) u₀ :=
    strictTargetMap_family w b b' ho hl z
  have hn : powerMap (𝟙_ SSet.{u}) u₀ ≫ unitEvaluation C' = unitEvaluation C ≫ u₀ := powerMap_unitEvaluation u₀
  let f : B ⟶ power (𝟙_ SSet.{u}) C := (strictExtensionEquiv b _ z).val.val
  exact (congrArg (fun g : B ⟶ power (𝟙_ SSet.{u}) C' ↦ g ≫ unitEvaluation C') h).trans
    ((Category.assoc f (powerMap _ u₀) (unitEvaluation C')).trans
      ((congrArg (f ≫ ·) hn).trans (Category.assoc f (unitEvaluation C) u₀).symm))

/-- The actual strict target comparison transfers a chosen ordinary diagonal
on the compared side to existence of an ordinary diagonal on the original side.
The inverse need not preserve that chosen diagonal on the nose. -/
theorem ordinaryExtension_of_targetMap_inverse
    (hinv : HasSimplicialHomotopyInverse (strictTargetMap w b b' ho hl))
    (β : OrdinaryExtension b') : Nonempty (OrdinaryExtension b) := by
  obtain ⟨t, _, _⟩ := hinv
  exact ⟨ordinaryOfPoint b (ordinaryPoint β ≫ t)⟩

end

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
