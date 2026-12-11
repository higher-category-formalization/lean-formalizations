module

public import LeanFormalizations.CompleteSegalSpaces.BisimplicialReedyTrivialLifting
public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalPullbacks
public import LeanFormalizations.CompleteSegalSpaces.ReedyLeibnizCotensor

import LeanFormalizations.CompleteSegalSpaces.CompleteSegalSimplicialCotensor
import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import LeanFormalizations.CompleteSegalSpaces.ReedyTerminalMaps
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct

/-!
# Representables of complete Segal spaces

The native zero-row representable of any complete Segal space sends Reedy
fibrations to quasicategory isofibrations. A lifting problem in its functor
space transposes to a lift from the empty bisimplicial set into the arbitrary
representing object against a trivial Reedy Leibniz map. Applying the
result to the terminal projection gives quasicategory structure on every
native functor space.

This is the representable-isofibration condition of Riehl–Verity,
*Elements of ∞-Category Theory*, Definition 1.2.1 and Proposition E.2.2.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Enriched Functor Limits MonoidalCategory MonoidalClosed MorphismProperty
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces MonoidalClosed

universe u
namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
/-- A simplicial map lifting on the left of quasicategory isofibrations
also lifts on the left of the native representable image of a Reedy fibration. -/
theorem hasLiftingProperty_completeSegalSpace_eCoyoneda_of_llp
    (A : CompleteSegalSpace.{u}) {X Y : CompleteSegalSpace.{u}} {f : X ⟶ Y}
    (hf : IsReedyFibration f.hom) {K L : SSet.{u}} (i : K ⟶ L)
    (hi : SSet.quasicategoryIsofibrations.llp i) :
    HasLiftingProperty i ((eCoyoneda SSet.{u} A).map f) := by
  let e := completeSegalSpace_eCoyonedaIso A
  apply (HasLiftingProperty.iff_of_arrow_iso_right i
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).2
  change HasLiftingProperty i (rowZero.map ((ihom A.obj).map f.hom))
  apply (verticallyDiscreteAdjRowZero.hasLiftingProperty_iff i _).1
  apply (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_isInitial_iff'
    (h := f.hom) initialIsInitial).1
  apply (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_iff).2
  let P := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (verticallyDiscrete.map i) f.hom
  have hP : IsReedyTrivialFibration P.π :=
    isReedyTrivialFibration_verticallyDiscreteLeibnizCotensor_of_llp i hi hf X.property Y.property P
  apply (isReedyTrivialFibration_iff_rlp_monomorphisms _).1 hP
  -- Both evaluations preserve the initial object, so the domain is
  -- empty in every bidegree.
  change Mono (initial.to A.obj)
  apply (NatTrans.mono_iff_mono_app _).2
  intro m
  apply (NatTrans.mono_iff_mono_app _).2
  intro n
  rw [mono_iff_injective]
  intro x
  let I := (⊥_ BisimplicialSet.{u})
  have h₁ := initialIsInitial.isInitialObj ((evaluation _ _).obj m) I
  have h₂ := h₁.isInitialObj ((evaluation _ _).obj n) (I.obj m)
  exact ((Types.initial_iff_empty _).1 ⟨h₂⟩).false x |>.elim

/-- Postcomposition with a Reedy fibration induces an isofibration on
the actual native functor spaces out of every complete Segal space. -/
theorem quasicategoryIsofibrations_map_completeSegalSpace_eCoyoneda
    (A : CompleteSegalSpace.{u}) {X Y : CompleteSegalSpace.{u}} {f : X ⟶ Y}
    (hf : IsReedyFibration f.hom) :
    SSet.quasicategoryIsofibrations ((eCoyoneda SSet.{u} A).map f) := by
  rw [SSet.quasicategoryIsofibrations_iff]
  constructor
  · rw [SSet.innerFibration_iff]
    intro K L i hi
    apply hasLiftingProperty_completeSegalSpace_eCoyoneda_of_llp A hf i
    intro U V p hp
    exact (SSet.innerFibration_iff p).1 ((SSet.quasicategoryIsofibrations_iff p).1 hp).1 i hi
  · exact hasLiftingProperty_completeSegalSpace_eCoyoneda_of_llp A hf _
      (fun _ _ p hp ↦ ((SSet.quasicategoryIsofibrations_iff p).1 hp).2)

/-- The actual functor space between two complete Segal spaces is a quasicategory. -/
theorem quasicategory_completeSegalSpace_eHom (A X : CompleteSegalSpace.{u}) :
    SSet.Quasicategory (A ⟶[SSet.{u}] X) := by
  let F := eCoyoneda SSet.{u} A
  let T := ⊤_ CompleteSegalSpace.{u}
  have : PreservesLimit (Functor.empty.{0} CompleteSegalSpace.{u}) F :=
    completeSegalSpace_preservesLimit_eCoyoneda _ A
  have hT := terminalIsTerminal.isTerminalObj F T
  let p := F.map (terminal.from X)
  exact (SSet.quasicategory_iff_of_isTerminal p hT).2
    ((SSet.quasicategoryIsofibrations_iff p).1
      (quasicategoryIsofibrations_map_completeSegalSpace_eCoyoneda A
        (completeSegalSpace_isReedyFibration_terminal_from X))).1

-- Pull back the terminal projection of the coherent nerve of the
-- directed three-point chain along a native cotensor of a discrete space.
-- The induced representable map lifts the coherent interval source.
set_option backward.isDefEq.respectTransparency false in
example :
    let V := coherentNerveOnQCat.obj (⟨nerve (Fin 3), inferInstance⟩ : SSet.QCat.{0})
    let U : CompleteSegalSpace.{0} := ⟨constantDiscrete Bool, isCompleteSegalSpaceSpec_constantDiscrete Bool⟩
    let A := completeSegalSpaceCotensorObj (Δ[1] : SSet.{0}) U
    let g := terminal.from A
    let p := terminal.from V
    let hp := completeSegalSpace_isReedyFibration_terminal_from V
    letI : HasLimit (cospan p g) := (hasConicalPullbackOfReedyFibration p g hp).toHasLimit
    let q := pullback.snd p g
    let F := eCoyoneda SSet.{0} V
    SSet.quasicategoryIsofibrations (F.map q) ∧
      SSet.Quasicategory (F.obj A) ∧
      HasLiftingProperty SSet.coherentIso.sourceInclusion (F.map q) := by
  intro V U A g p hp q F
  let : HasLimit (cospan p g) := (hasConicalPullbackOfReedyFibration p g hp).toHasLimit
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{0}
  let : CreatesLimit (cospan p g) I := createsPullbackOfReedyFibration p g hp
  have hq : IsReedyFibration q.hom :=
    isReedyFibration_of_isPullback (I.map_isPullback (IsPullback.of_hasPullback p g)) hp
  have h := quasicategoryIsofibrations_map_completeSegalSpace_eCoyoneda V hq
  exact ⟨h, quasicategory_completeSegalSpace_eHom V A, ((SSet.quasicategoryIsofibrations_iff _).1 h).2⟩

end LeanFormalizations.CompleteSegalSpaces
