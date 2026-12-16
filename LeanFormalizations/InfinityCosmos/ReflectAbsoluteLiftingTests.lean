module

import LeanFormalizations.InfinityCosmos.ReflectAbsoluteLifting
import LeanFormalizations.InfinityCosmos.AbsoluteLiftingAdjunction
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

open CategoryTheory Bicategory Enriched Limits SimplicialCategory
open scoped Bicategory Simplicial

namespace LeanFormalizations.RV1610NativeRegression

open InfinityCosmos HomotopyTwoCategory AbsoluteLiftingAdjunction
open AbsoluteLiftingReflection SSet CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

noncomputable section

/-- Both directions concern the actual coherent-nerve image of the specified
counit of the reverse adjunction of the walking-isomorphism projection.
The counit's source is not an identity map. -/
example :
    let X : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let r : X ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
    let N := coherentNerveCosmologicalFunctor.{0}
    let under := underlyingFunctor N.enriched
    ∃ (f : Y ⟶ X) (s : Bicategory.Adjunction (ofHom f) (ofHom r)),
      r ≫ f ≠ 𝟙 X ∧
      (Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom r) s.counit)) ↔
        Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom (under.map r))
          (N.mapRightLiftingCell f (𝟙 X) r s.counit)))) ∧
      Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom (under.map r))
        (N.mapRightLiftingCell f (𝟙 X) r s.counit))) := by
  intro X Y r N under
  have hr : IsRepresentableEquivalence r :=
    (QCat.categoricalEquivalences_iff_representable r).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hr
  let f : Y ⟶ X := e.inv
  let re : Bicategory.Equivalence (of Y) (of X) :=
    Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  let s : Bicategory.Adjunction (ofHom f) (ofHom r) := re.adj
  have h := coherentNerveCosmologicalFunctor_isBiequivalence.{0}.mapRightLifting_isAbsKan_iff
    f (𝟙 X) r s.counit
  refine ⟨f, s, ?_, h, h.mp ⟨isAbsoluteRightKanLift s⟩⟩
  intro hid
  let : IsSplitMono r := IsSplitMono.mk' ⟨f, hid⟩
  let p := (ObjectProperty.ι Quasicategory).map r
  have hinj : Function.Injective (p.app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).mp inferInstance
  have he : p.app _ coherentIso.x₀ = p.app _ coherentIso.x₁ := by
    apply yonedaEquiv.symm.injective
    exact terminal.hom_ext _ _
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (hinj he))

/-- In the same actual comparison, left reflection takes the supplied left
lifting and its mapped unit, not a newly chosen lift. -/
example {A B C : HomotopyTwoCategory QCat.{0}} {f : B ⟶ A} {g : C ⟶ A}
    (t : LeftLift f g)
    (h : Nonempty (LeftLift.IsAbsKan
      (mapLeftLift coherentNerveCosmologicalFunctor.{0}.homotopyTwoFunctor.toPseudofunctor t))) :
    Nonempty (LeftLift.IsAbsKan t) :=
  coherentNerveCosmologicalFunctor.{0}.reflectLeftLifting_isAbsKan
    coherentNerveCosmologicalFunctor_isBiequivalence.{0}.fullyFaithful_mapFunctor t h

end

end LeanFormalizations.RV1610NativeRegression
