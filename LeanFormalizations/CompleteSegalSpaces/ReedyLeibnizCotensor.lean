module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct

import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
import LeanFormalizations.CompleteSegalSpaces.CompleteSegalRelativeRestriction
import LeanFormalizations.CompleteSegalSpaces.RelativeReedyFibrations
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Ambient Reedy fibrations and Leibniz cotensors

Pushout products of horizontal maps remain horizontal after vertical
discretization. Associativity of pushout products then converts the
lift against a Leibniz cotensor into an exterior boundary calculation
against the original Reedy fibration. The horizontal pushout product
is a monomorphism. This gives the ambient lifting clause for the
complete Segal space model in Riehl–Verity, *Elements of ∞-Category
Theory*, 1.2.1, E.1.3(i), and E.2.2. A transposed relative
restriction is a quasicategory isofibration when both simplicial
spaces are complete Segal. This gives trivial Reedy Leibniz
cotensors for weights with the left lifting property against
quasicategory isofibrations.
-/

@[expose] public section

open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed Opposite MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u
namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
private noncomputable def verticallyDiscretePushoutProductIso {K L A B : SSet.{u}}
    (i : K ⟶ L) (j : A ⟶ B) :
    Arrow.mk (verticallyDiscrete.map ((Arrow.mk i □ Arrow.mk j).hom)) ≅
      Arrow.mk (verticallyDiscrete.map i) □ Arrow.mk (verticallyDiscrete.map j) := by
  let V := verticallyDiscrete.{u}
  let : PreservesColimits V := verticallyDiscreteAdjRowZero.leftAdjoint_preservesColimits
  let s := V.map_isPushout (IsPushout.of_hasPushout (i ▷ A) (K ◁ j))
  refine Arrow.isoMk s.isoPushout (Iso.refl _) ?_
  apply s.hom_ext
  · simp only [Iso.refl_hom, Category.comp_id, IsPushout.inl_isoPushout_hom_assoc]
    change pushout.inl (V.map (i ▷ A)) (V.map (K ◁ j)) ≫
        pushout.desc (V.obj L ◁ V.map j) (V.map i ▷ V.obj B) _ =
      V.map (pushout.inl (i ▷ A) (K ◁ j)) ≫ V.map (pushout.desc (L ◁ j) (i ▷ B) _)
    rw [← V.map_comp, pushout.inl_desc, pushout.inl_desc]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, IsPushout.inr_isoPushout_hom_assoc]
    change pushout.inr (V.map (i ▷ A)) (V.map (K ◁ j)) ≫
        pushout.desc (V.obj L ◁ V.map j) (V.map i ▷ V.obj B) _ =
      V.map (pushout.inr (i ▷ A) (K ◁ j)) ≫ V.map (pushout.desc (L ◁ j) (i ▷ B) _)
    rw [← V.map_comp, pushout.inr_desc, pushout.inr_desc]
    rfl

set_option backward.isDefEq.respectTransparency false in
private noncomputable def exteriorPushoutProductAssocIso {K L A B P Q : SSet.{u}}
    (i : K ⟶ L) (h : A ⟶ B) (j : P ⟶ Q) :
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
      (verticallyDiscrete.map i)
      (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι).ι ≅
    Arrow.mk (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
      ((Arrow.mk i □ Arrow.mk h).hom) j).ι := by
  let I := Arrow.mk (verticallyDiscrete.map i)
  let H := Arrow.mk (verticallyDiscrete.map h)
  let J := Arrow.mk (horizontalColumnFunctors.flip.map (verticallyDiscrete.map j))
  change (I □ (H □ J)) ≅ Arrow.mk (verticallyDiscrete.map ((Arrow.mk i □ Arrow.mk h).hom)) □ J
  exact (MonoidalCategory.Arrow.PushoutProduct.associator I H J).symm ≪≫
    ((MonoidalCategory.Arrow.pushoutProduct.mapIso (verticallyDiscretePushoutProductIso i h).symm).app J)

set_option backward.isDefEq.respectTransparency false in
/-- The actual ambient Leibniz cotensor of a Reedy fibration by a
monomorphism of vertically discrete simplicial weights is Reedy. -/
theorem isReedyFibration_verticallyDiscreteLeibnizCotensor {K L : SSet.{u}}
    {X Y : BisimplicialSet.{u}} (i : K ⟶ L) [Mono i] {f : X ⟶ Y}
    (hf : IsReedyFibration f)
    (sq : MonoidalClosed.internalHom.PullbackObjObj (verticallyDiscrete.map i) f) :
    IsReedyFibration sq.π := by
  apply (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).2
  intro P Q g hg
  rcases hg with ⟨⟨n, m, a⟩⟩
  let h := (SSet.boundary.{u} n).ι
  let j := (SSet.horn.{u} (m + 1) a).ι
  let g := (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι
  let composite := Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u})
    (verticallyDiscrete.map i) g
  change HasLiftingProperty g sq.π
  apply (internalHomAdjunction₂.hasLiftingProperty_iff composite sq).1
  apply (HasLiftingProperty.iff_of_arrow_iso_left (exteriorPushoutProductAssocIso i h j) f).2
  let k := (Arrow.mk i □ Arrow.mk h).hom
  let : Mono k := SSet.mono_pushoutProduct (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i h)
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct k j f).1
  have hk := (isReedyFibration_iff_relativeHorizontalRestriction_mono f).1 hf k
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 hk j
    (SSet.modelCategoryQuillen.horn_ι_mem_J (m + 1) a)

set_option backward.isDefEq.respectTransparency false in
/-- Cotensoring by any vertically discrete weight preserves Reedy
fibrations on the actual internal-hom map. -/
theorem isReedyFibration_ihom_verticallyDiscrete_map {X Y : BisimplicialSet.{u}} {f : X ⟶ Y}
    (hf : IsReedyFibration f) (K : SSet.{u}) :
    IsReedyFibration ((ihom (verticallyDiscrete.obj K)).map f) := by
  let : PreservesColimits verticallyDiscrete.{u} := verticallyDiscreteAdjRowZero.leftAdjoint_preservesColimits
  let i := initial.to K
  exact isReedyFibration_verticallyDiscreteLeibnizCotensor i hf
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom
      (verticallyDiscrete.map i) f (initialIsInitial.isInitialObj _ _))

-- The boundary of the walking arrow fixes its two endpoints.
-- The relative cotensor records both endpoint restrictions in the
-- source and the whole family over the nonterminal base.
set_option backward.isDefEq.respectTransparency false in
example :
    let Y := nerve (Fin 2)
    let X := SSet.coherentIso.{0} ⨯ Y
    let f : X ⟶ Y := prod.snd
    let g := coherentNerve.map f
    let i := verticallyDiscrete.map (SSet.boundary.{0} 1).ι
    let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i g
    IsReedyFibration P.π ∧
      P.π ≫ P.fst = (MonoidalClosed.pre i).app (coherentNerve.obj X) ∧
      P.π ≫ P.snd = (ihom (verticallyDiscrete.obj (Δ[1] : SSet.{0}))).map g := by
  intro Y X f g i P
  have hf : SSet.quasicategoryIsofibrations f :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso.{0})
  exact ⟨isReedyFibration_verticallyDiscreteLeibnizCotensor _
    (coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hf) P, P.π_fst, P.π_snd⟩

set_option backward.isDefEq.respectTransparency false in
/-- The relative restriction of a complete Segal Reedy fibration
along any vertical monomorphism is a quasicategory isofibration after transposition. -/
theorem quasicategoryIsofibrations_relativeTransposeHorizontalRestriction
    {X Y : BisimplicialSet.{u}} {f : X ⟶ Y} (hf : IsReedyFibration f)
    (hX : IsCompleteSegalSpaceSpec X) (hY : IsCompleteSegalSpaceSpec Y)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    SSet.quasicategoryIsofibrations (relativeHorizontalRestriction (horizontalColumnFunctors.flip.map f) j) := by
  rw [SSet.quasicategoryIsofibrations_iff]
  constructor
  · rw [SSet.innerFibration_iff]
    rintro U V k @⟨n, i, h₀, h₁⟩
    apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose f (SSet.horn (n + 2) i).ι j).1
    exact relativeHorizontalRestriction_innerHorn_rlp_monomorphisms hf hX.1 hY.1 n i h₀ h₁ j inferInstance
  · exact (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose f SSet.coherentIso.sourceInclusion j).1
      (relativeHorizontalRestriction_coherentSource_rlp_monomorphisms hf hX hY j inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- The actual relative restriction target after transposition is
a quasicategory. -/
theorem quasicategory_relativeTransposeHorizontalRestrictionTarget
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (hX : IsCompleteSegalSpaceSpec X) (hY : IsCompleteSegalSpaceSpec Y)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    SSet.Quasicategory (relativeHorizontalRestrictionTarget (horizontalColumnFunctors.flip.map f) j) := by
  let Z := transposeSimplicialSpace Y
  let g := horizontalWeightedLimitMap (horizontalColumnFunctors.flip.map f) A
  let : SSet.Quasicategory
      (horizontalWeightedLimit (transposeSimplicialSpace X) A) :=
    quasicategory_transposeHorizontalWeightedLimit_of_isSegalSpace hX.1 A
  have p : SSet.quasicategoryIsofibrations (horizontalRestriction Z j) :=
    ((isCompleteSegalSpaceSpec_iff_transpose_isofibrations Y).1 hY).2 j
  exact (SSet.quasicategory_and_isofibration_of_isPullback
    (IsPullback.of_hasPullback g (horizontalRestriction Z j)).flip p).1

set_option backward.isDefEq.respectTransparency false in
/-- For a complete Segal Reedy fibration, the Leibniz cotensor along a
weight that lifts on the left of quasicategory isofibrations is a
trivial Reedy fibration. -/
theorem isReedyTrivialFibration_verticallyDiscreteLeibnizCotensor_of_llp
    {K L : SSet.{u}} {X Y : BisimplicialSet.{u}} {f : X ⟶ Y} (i : K ⟶ L)
    (hi : SSet.quasicategoryIsofibrations.llp i) (hf : IsReedyFibration f)
    (hX : IsCompleteSegalSpaceSpec X) (hY : IsCompleteSegalSpaceSpec Y)
    (sq : MonoidalClosed.internalHom.PullbackObjObj (verticallyDiscrete.map i) f) :
    IsReedyTrivialFibration sq.π := by
  apply (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono _).2
  intro P Q h hh A B j hj
  let : Mono j := hj
  let T := relativeHorizontalRestriction (horizontalColumnFunctors.flip.map f) j
  let : SSet.Quasicategory (relativeHorizontalRestrictionTarget (horizontalColumnFunctors.flip.map f) j) :=
    quasicategory_relativeTransposeHorizontalRestrictionTarget f hX hY j
  have hT : SSet.quasicategoryIsofibrations T :=
    quasicategoryIsofibrations_relativeTransposeHorizontalRestriction hf hX hY j
  let C := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom h T
  have hC : SSet.quasicategoryIsofibrations C.π :=
    Quasicategories.quasicategoryIsofibrations_leibnizCotensor hT C
  let k := (Arrow.mk i □ Arrow.mk h).hom
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct h j sq.π).2
  apply (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) (verticallyDiscrete.map i)
      (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct h j).ι) sq).1
  apply (HasLiftingProperty.iff_of_arrow_iso_left (exteriorPushoutProductAssocIso i h j) f).2
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct k j f).1
  apply (relativeHorizontalRestriction_hasLiftingProperty_iff_transpose f k j).2
  apply (HasLiftingProperty.iff_of_arrow_iso_left
    (MonoidalCategory.Arrow.PushoutProduct.braiding (Arrow.mk i) (Arrow.mk h)) T).2
  exact (internalHomAdjunction₂.hasLiftingProperty_iff
    (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) h i) C).2 (hi C.π hC)

-- The coherent interval provides the lifting test for the Leibniz
-- cotensor over a genuinely nonterminal horizontal base.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := nerve (Fin 2)
    let A := nerve (Fin 3) ⨯ B
    let f : A ⟶ B := prod.snd
    let g := coherentNerve.map f
    let i := verticallyDiscrete.map SSet.coherentIso.sourceInclusion.{0}
    let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i g
    IsReedyTrivialFibration P.π ∧
      HasLiftingProperty (SSet.boundary.{0} 1).ι (relativeMatchingMap P.π 1) := by
  intro B A f g i P
  have hf : SSet.quasicategoryIsofibrations f :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from (nerve (Fin 3)))
  let : SSet.InnerFibration f := ((SSet.quasicategoryIsofibrations_iff f).1 hf).1
  let : SSet.Quasicategory A := SSet.quasicategory_of_innerFibration f
  have hi : SSet.quasicategoryIsofibrations.llp SSet.coherentIso.sourceInclusion.{0} :=
    fun _ _ p hp ↦ ((SSet.quasicategoryIsofibrations_iff p).1 hp).2
  have hP := isReedyTrivialFibration_verticallyDiscreteLeibnizCotensor_of_llp
    SSet.coherentIso.sourceInclusion hi (coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hf)
    (coherentNerve_completeSegal_conditions_of_quasicategory A)
    (coherentNerve_completeSegal_conditions_of_quasicategory B) P
  exact ⟨hP, hP 1 _ inferInstance⟩

end LeanFormalizations.CompleteSegalSpaces
