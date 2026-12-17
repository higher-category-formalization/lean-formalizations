module

public import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation
public import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration

import LeanFormalizations.CompleteSegalSpaces.CompleteSegalPullbacks
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Restricting vertical sections along rowwise categorical anodyne maps

For a Reedy fibration over a Reedy-fibrant simplicial space, relative
matching targets are Kan, so the matching maps are categorical fibrations.
Reedy lifting applies to the pushout product of a rowwise categorical
anodyne map with a vertical parameter inclusion. The family equivalence
then gives the right lifting property against all monomorphisms for
restriction between the actual vertical slice mapping spaces.

In particular, this compares section spaces without passing to components.
The last formula records evaluation at a marked point on the source.
-/

@[expose] public section

open CategoryTheory Functor Limits MonoidalCategory Opposite MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open LeanFormalizations.CompleteSegalSpaces

universe u
namespace LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction

/-- Reedy-fibrant simplicial spaces have Kan weighted limits for every
horizontal weight, not just the standard simplices. -/
theorem kanComplex_horizontalWeightedLimit {X : BisimplicialSet.{u}}
    (hx : IsReedyFibrant X) (K : SSet.{u}) :
    (horizontalWeightedLimit X K).KanComplex := by
  let i := initialBoundaryZero.to K
  let : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    rintro ⟨x, hx⟩
    have h : (SSet.boundary.{u} 0) = ⊥ := SSet.boundary_zero
    rw [h] at hx
    exact False.elim hx
  exact (isFibrant_iff_of_isTerminal (horizontalRestriction X i)
    (matchingObjectZeroTerminal X)).2 (horizontalRestriction_fibration_of_isReedyFibrant hx i)

/-- Relative matching objects over a Reedy-fibrant base are Kan. -/
theorem kanComplex_relativeMatchingObject {E X : BisimplicialSet.{u}} {p : E ⟶ X}
    (hp : IsReedyFibration p) (hx : IsReedyFibrant X) (n : ℕ) :
    (relativeMatchingObject p n).KanComplex := by
  let a := horizontalWeightedLimitMap p ∂Δ[n]
  let b := matchingMap X n
  let : (matchingObject E n).KanComplex :=
    kanComplex_horizontalWeightedLimit (isReedyFibrant_of_isReedyFibration hp hx) _
  let : Fibration (pullback.fst a b) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback a b).flip
        ((SSet.modelCategoryQuillen.fibration_iff _).1 (hx n)))
  exact isFibrant_of_fibration (pullback.fst a b)

/-- Kan lifting and fibrancy of the matching target give categorical lifting.
This step would be unjustified with no control on the matching target. -/
theorem categoricalFibrations_relativeMatchingMap {E X : BisimplicialSet.{u}} {p : E ⟶ X}
    (hp : IsReedyFibration p) (hx : IsReedyFibrant X) (n : ℕ) :
    SSet.categoricalFibrations (relativeMatchingMap p n) := by
  let : (relativeMatchingObject p n).KanComplex := kanComplex_relativeMatchingObject hp hx n
  let q := relativeMatchingMap p n
  let : Fibration q := hp n
  have h : fibrations SSet q := mem_fibrations q
  rw [kanFibrations_eq_left_inf_right] at h
  have hL : leftFibrations q := h.1
  exact SSet.categoricalFibrations_of_quasicategoryIsofibrations
    ((SSet.quasicategoryIsofibrations_iff q).2
      ⟨⟨leftFibrations_le_innerFibrations _ hL⟩, leftAnodyneExtensions_coherentSource q hL⟩)

/-- Pointwise pushout product in the horizontal index. -/
noncomputable def rowPushoutProduct {A B K L : BisimplicialSet.{u}}
    {i : A ⟶ B} {j : K ⟶ L}
    (s : (curriedTensor BisimplicialSet).PushoutObjObj i j) (d : SimplexCategoryᵒᵖ) :
    (curriedTensor SSet).PushoutObjObj (i.app d) (j.app d) where
  pt := s.pt.obj d
  inl := s.inl.app d
  inr := s.inr.app d
  isPushout := ((evaluation _ SSet.{u}).obj d).map_isPushout s.isPushout
  ι := s.ι.app d
  inl_ι := NatTrans.congr_app s.inl_ι d
  inr_ι := NatTrans.congr_app s.inr_ι d

/-- Horizontal rows of the mixed map are categorically anodyne. -/
theorem categoricalAnodyneExtensions_rowPushoutProduct {A B K L : BisimplicialSet.{u}}
    {i : A ⟶ B} {j : K ⟶ L}
    (hi : ∀ n : ℕ, SSet.categoricalAnodyneExtensions (i.app (op ⦋n⦌)))
    [Mono j] (s : (curriedTensor BisimplicialSet).PushoutObjObj i j) (n : ℕ) :
    SSet.categoricalAnodyneExtensions (s.ι.app (op ⦋n⦌)) := by
  let : Mono (i.app (op ⦋n⦌)) := (hi n).1
  let : Mono (j.app (op ⦋n⦌)) := (NatTrans.mono_iff_mono_app j).1 inferInstance _
  exact SSet.categoricalAnodyneExtensions_pushoutObjObjι (rowPushoutProduct s (op ⦋n⦌))
    (.inl (hi n).2)

/-- Every Reedy fibration over a Reedy-fibrant base lifts against a mixed map
whose comparison is a rowwise categorical anodyne extension. -/
theorem hasLiftingProperty_pushoutProduct {A B K L E X : BisimplicialSet.{u}} {i : A ⟶ B} {j : K ⟶ L}
    (hi : ∀ n : ℕ, SSet.categoricalAnodyneExtensions (i.app (op ⦋n⦌)))
    [Mono j] (s : (curriedTensor BisimplicialSet).PushoutObjObj i j)
    {p : E ⟶ X} (hp : IsReedyFibration p) (hx : IsReedyFibrant X) :
    HasLiftingProperty s.ι p :=
  hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
    (categoricalAnodyneExtensions_rowPushoutProduct hi s) (categoricalFibrations_relativeMatchingMap hp hx)

open MonoidalClosed
open CartesianMonoidalCategory (fst)

/-- Vertical parameter change as a map of bisimplicial sets. -/
abbrev parameterMap {K L : SSet.{u}} (j : K ⟶ L) : verticalParameter K ⟶ verticalParameter L :=
  horizontalColumnFunctors.flip.map (verticallyDiscrete.map j)

theorem mono_parameterMap {K L : SSet.{u}} (j : K ⟶ L) [Mono j] : Mono (parameterMap j) :=
  (NatTrans.mono_iff_mono_app _).2 (fun _ => (inferInstance : Mono j))

/-- Mapping-family equivalence is natural in the moving parameter. -/
theorem verticalMappingFamilyEquiv_precomp {A E : BisimplicialSet.{u}} {K L : SSet.{u}}
    (j : K ⟶ L) (g : L ⟶ verticalMappingObject A E) :
    verticalMappingFamilyEquiv A E K (j ≫ g) =
      A ◁ parameterMap j ≫ verticalMappingFamilyEquiv A E L g := by
  let U := (ihom A).obj E
  have h : (verticalParameterHomEquiv K U).symm (j ≫ g) =
      parameterMap j ≫ (verticalParameterHomEquiv L U).symm g := by
    exact congrArg horizontalColumnFunctors.flip.map
      (verticallyDiscreteAdjRowZero.homEquiv_naturality_left_symm
        (Y := transposeSimplicialSpace U) j g)
  change uncurry ((verticalParameterHomEquiv K U).symm (j ≫ g)) =
    A ◁ parameterMap j ≫ uncurry ((verticalParameterHomEquiv L U).symm g)
  rw [h, uncurry_natural_left]

/-- Underlying family of the actual (not truncated) slice mapping space. -/
noncomputable abbrev family {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (f : A ⟶ X)
    {K : SSet.{u}} (a : K ⟶ verticalSliceMappingSpace p f) : A ⊗ verticalParameter K ⟶ E :=
  (verticalSliceMappingSpaceHomEquiv p f K a).val

theorem family_precomp {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (f : A ⟶ X)
    {K L : SSet.{u}} (j : K ⟶ L) (a : L ⟶ verticalSliceMappingSpace p f) :
    family p f (j ≫ a) = A ◁ parameterMap j ≫ family p f a := by
  let π := pullback.fst (((ihom A).map p).app (op ⦋0⦌)) (verticalDiagramPoint f)
  change verticalMappingFamilyEquiv A E K ((j ≫ a) ≫ π) =
    A ◁ parameterMap j ≫ verticalMappingFamilyEquiv A E L (a ≫ π)
  rw [Category.assoc, verticalMappingFamilyEquiv_precomp]

theorem family_comp {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (f : A ⟶ X)
    {K : SSet.{u}} (a : K ⟶ verticalSliceMappingSpace p f) :
    family p f a ≫ p = fst A (verticalParameter K) ≫ f :=
  (verticalSliceMappingSpaceHomEquiv p f K a).property

theorem hom_ext {A E X : BisimplicialSet.{u}} (p : E ⟶ X) (f : A ⟶ X)
    {K : SSet.{u}} {a b : K ⟶ verticalSliceMappingSpace p f} (h : family p f a = family p f b) :
    a = b := (verticalSliceMappingSpaceHomEquiv p f K).injective (Subtype.ext h)

/-- Restriction on the actual enriched section objects, defined by the universal family. -/
noncomputable def restriction {A B E X : BisimplicialSet.{u}} (i : A ⟶ B)
    (p : E ⟶ X) (f : B ⟶ X) :
    verticalSliceMappingSpace p f ⟶ verticalSliceMappingSpace p (i ≫ f) :=
  (verticalSliceMappingSpaceHomEquiv p (i ≫ f) _).symm
    ⟨i ▷ _ ≫ family p f (𝟙 _), by
      rw [Category.assoc, family_comp, CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩

theorem family_restriction {A B E X : BisimplicialSet.{u}} (i : A ⟶ B)
    (p : E ⟶ X) (f : B ⟶ X) {K : SSet.{u}} (a : K ⟶ verticalSliceMappingSpace p f) :
    family p (i ≫ f) (a ≫ restriction i p f) = i ▷ verticalParameter K ≫ family p f a := by
  have hr : family p (i ≫ f) (restriction i p f) = i ▷ _ ≫ family p f (𝟙 _) :=
    congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p (i ≫ f) _).apply_symm_apply _)
  rw [family_precomp, hr, whisker_exchange_assoc, ← family_precomp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- A mixed lift in simplicial spaces fills the literal section-space square. -/
theorem hasLiftingProperty_restriction {A B E X : BisimplicialSet.{u}} (i : A ⟶ B)
    (p : E ⟶ X) (f : B ⟶ X) {K L : SSet.{u}} (j : K ⟶ L)
    (s : (curriedTensor BisimplicialSet).PushoutObjObj i (parameterMap j))
    (h : HasLiftingProperty s.ι p) : HasLiftingProperty j (restriction i p f) := by
  constructor
  intro a b sq
  have hw : i ▷ verticalParameter K ≫ family p f a = A ◁ parameterMap j ≫ family p (i ≫ f) b := by
    rw [← family_restriction, sq.w, family_precomp]
  let d := s.isPushout.desc (family p f a) (family p (i ≫ f) b) hw
  have hd₀ : s.inl ≫ d = family p f a := s.isPushout.inl_desc _ _ hw
  have hd₁ : s.inr ≫ d = family p (i ≫ f) b := s.isPushout.inr_desc _ _ hw
  have hl : s.inl ≫ s.ι = B ◁ parameterMap j := s.inl_ι
  have hr : s.inr ≫ s.ι = i ▷ verticalParameter L := s.inr_ι
  have t : CommSq d s.ι p (fst B (verticalParameter L) ≫ f) := by
    constructor
    apply s.hom_ext
    · rw [← Category.assoc, hd₀, family_comp, ← Category.assoc, hl,
        CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [← Category.assoc, hd₁, family_comp, reassoc_of% hr,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
  let u := (verticalSliceMappingSpaceHomEquiv p f L).symm ⟨t.lift, t.fac_right⟩
  have hu : family p f u = t.lift :=
    congrArg Subtype.val ((verticalSliceMappingSpaceHomEquiv p f L).apply_symm_apply _)
  refine CommSq.HasLift.mk' ⟨u, ?_, ?_⟩
  · apply hom_ext p f
    rw [family_precomp, hu, ← hl, Category.assoc, t.fac_left, hd₀]
  · apply hom_ext p (i ≫ f)
    rw [family_restriction, hu, ← hr, Category.assoc, t.fac_left, hd₁]

/-- Monic rowwise categorical equivalences give a trivial Kan fibration on
actual vertical sections for every Reedy coefficient over a fibrant base. -/
theorem rlp_monomorphisms_restriction {A B E X : BisimplicialSet.{u}} {i : A ⟶ B}
    (hi : ∀ n : ℕ, SSet.categoricalAnodyneExtensions (i.app (op ⦋n⦌)))
    {p : E ⟶ X} (hp : IsReedyFibration p) (hx : IsReedyFibrant X) (f : B ⟶ X) :
    (monomorphisms SSet).rlp (restriction i p f) := by
  intro K L j hj
  let : Mono j := hj
  let : Mono (parameterMap j) := mono_parameterMap j
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet) i (parameterMap j)
  exact hasLiftingProperty_restriction i p f j s (hasLiftingProperty_pushoutProduct hi s hp hx)

/-- Formula for the first projection of the family-defined comparison. -/
theorem restriction_fst {A B E X : BisimplicialSet.{u}} (i : A ⟶ B)
    (p : E ⟶ X) (f : B ⟶ X) :
    restriction i p f ≫ pullback.fst _ _ =
      pullback.fst (((ihom B).map p).app (op ⦋0⦌)) (verticalDiagramPoint f) ≫
        ((pre i).app E).app (op ⦋0⦌) := by
  let K := verticalSliceMappingSpace p f
  let g := pullback.fst (((ihom B).map p).app (op ⦋0⦌)) (verticalDiagramPoint f)
  apply (verticalMappingFamilyEquiv A E K).injective
  have h : (verticalParameterHomEquiv K ((ihom A).obj E)).symm
      (g ≫ ((pre i).app E).app (op ⦋0⦌)) =
      (verticalParameterHomEquiv K ((ihom B).obj E)).symm g ≫ (pre i).app E :=
    congrArg horizontalColumnFunctors.flip.map
      (verticallyDiscreteAdjRowZero.homEquiv_naturality_right_symm
        (Y := transposeSimplicialSpace ((ihom B).obj E)) g
        (horizontalColumnFunctors.flip.map ((pre i).app E)))
  change family p (i ≫ f) (restriction i p f) =
    uncurry ((verticalParameterHomEquiv K ((ihom A).obj E)).symm
      (g ≫ ((pre i).app E).app (op ⦋0⦌)))
  rw [h, uncurry_pre_app]
  have hr := family_restriction i p f (𝟙 _)
  rw [Category.id_comp] at hr
  rw [hr]
  change i ▷ _ ≫ verticalMappingFamilyEquiv B E K (𝟙 _ ≫ g) =
    i ▷ _ ≫ verticalMappingFamilyEquiv B E K g
  rw [Category.id_comp]

/-- Marked evaluation is compatible with the same comparison on the nose,
including the specified point of the strict fiber. -/
theorem restriction_evaluation_fst {A B E X : BisimplicialSet.{u}} (i : A ⟶ B)
    (p : E ⟶ X) (f : B ⟶ X) (z : vertexObject ⟶ A) :
    restriction i p f ≫ verticalSlicePointEvaluation p (i ≫ f) z ≫
      pullback.fst _ _ =
    verticalSlicePointEvaluation p f (z ≫ i) ≫ pullback.fst _ _ := by
  have he : (pre i).app E ≫ evaluationAtPoint z E = evaluationAtPoint (z ≫ i) E := by
    let m := (pre i).app E
    let U := (ihom B).obj E
    have ht : m ≫ vertexObjectIsTerminal.from ((ihom A).obj E) =
        vertexObjectIsTerminal.from U := vertexObjectIsTerminal.hom_ext _ _
    have hu := uncurry_pre i E
    rw [uncurry_eq] at hu
    unfold evaluationAtPoint
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ← Category.assoc, ht,
      Category.comp_id]
    have hv := CartesianMonoidalCategory.lift_whiskerLeft
      (vertexObjectIsTerminal.from U ≫ z) (𝟙 U) m
    rw [Category.id_comp] at hv
    rw [← hv, Category.assoc, hu,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, Category.assoc]
  unfold verticalSlicePointEvaluation
  rw [pullback.lift_fst, pullback.lift_fst, ← Category.assoc, restriction_fst, Category.assoc,
    ← NatTrans.comp_app, he]

end LeanFormalizations.CompleteSegalSpaces.ReedySliceRestriction
