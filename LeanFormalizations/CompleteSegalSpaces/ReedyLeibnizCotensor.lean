module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct

import LeanFormalizations.CompleteSegalSpaces.RelativeReedyFibrations
import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Ambient Reedy fibrations and Leibniz cotensors

Pushout products of horizontal maps remain horizontal after vertical
discretization. Associativity of pushout products then converts the
lift against a Leibniz cotensor into an exterior boundary calculation
against the original Reedy fibration. The horizontal pushout product
is a monomorphism. This gives the ambient lifting clause for the
complete Segal space model in Riehl–Verity, *Elements of ∞-Category
Theory*, 1.2.1, E.1.3(i), and E.2.2.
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

end LeanFormalizations.CompleteSegalSpaces
