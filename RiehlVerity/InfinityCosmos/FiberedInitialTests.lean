module

import RiehlVerity.InfinityCosmos.FiberedInitial
import LeanFormalizations.Quasicategories.DiscreteTargetLabels
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# Initial elements in genuine slice homotopy 2-categories

Compare the projection from the walking isomorphism with the projection
from two discrete points, following the example in
`CosmologicalRightInverseAdjunctions`. A strict section alone is insufficient.
-/

open CategoryTheory Limits MonoidalCategory SimplicialCategory SSet Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.FiberedInitialTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces Quasicategories.DiscreteTargetLabels

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

noncomputable section

private def pt : QCat.{0} :=
  ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩⟩

private def I : QCat.{0} := ⟨coherentIso, inferInstance⟩
private def q : I ⟶ pt := ObjectProperty.homMk (terminal.from coherentIso)
private theorem hq : quasicategoryIsofibrations q.hom :=
  quasicategoryIsofibrations_terminal_from coherentIso

private theorem positive :
    (Slice.mk (K := quasicategoryInfinityCosmos) q hq).HasFiberedInitial := by
  have h : IsRepresentableEquivalence q :=
    (QCat.categoricalEquivalences_iff_representable q).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos h
  let d := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  exact (Slice.hasFiberedInitial_iff _).mpr ⟨d.hom, d.adj, d.unit.isIso_hom⟩

private theorem nerve_case :
    (Slice.mk (K := completeSegalSpaceInfinityCosmos) (coherentNerveOnQCat.map q)
      (@coherentNerve_isReedyFibration_of_quasicategoryIsofibrations I.obj pt.obj
        pt.property _ hq)).HasFiberedInitial :=
  (coherentNerve_hasFiberedInitial_iff q hq).mp positive

private theorem discreteKan : KanComplex (disc Bool) := by
  let m : disc Bool ⟶ (𝟙_ SSet.{0}) := SSet.const PUnit.unit
  exact (isFibrant_iff_of_isTerminal m CartesianMonoidalCategory.isTerminalTensorUnit).mpr
    (SSet.fibration_of_const m)

private def two : QCat.{0} := by
  have := discreteKan
  exact ⟨disc Bool, inferInstance⟩

private def p : two ⟶ pt := ObjectProperty.homMk (terminal.from two.obj)
private theorem hp : quasicategoryIsofibrations p.hom := by
  let : two.obj.Quasicategory := two.property
  exact quasicategoryIsofibrations_terminal_from two.obj

private theorem has_section : ∃ s : pt ⟶ two, s ≫ p = 𝟙 pt :=
  ⟨ObjectProperty.homMk (SSet.const (Y := disc Bool) false),
    ObjectProperty.hom_ext _ (terminal.hom_ext _ _)⟩

private theorem negative :
    ¬ (Slice.mk (K := quasicategoryInfinityCosmos) p hp).HasFiberedInitial := by
  intro h
  obtain ⟨l, a, _⟩ := (Slice.hasFiberedInitial_iff _).mp h
  let : (sHom two two).Quasicategory :=
    quasicategoryInfinityCosmos.functorSpaceQuasicategory two two
  obtain ⟨e, _⟩ := HomotopyTwoCategory.exists_edge (X := two) (Y := two) a.counit
  let j : disc (π₀ (disc Bool) → Bool) ≅ sHom two two := internalHomIso (disc Bool) Bool
  have eq : (j.inv.app _ (homEquiv' two two (p ≫ (show pt ⟶ two from l)))) =
      j.inv.app _ (homEquiv' two two (𝟙 two)) :=
    (e.map j.inv).src_eq.symm.trans (e.map j.inv).tgt_eq
  have hl : p ≫ (show pt ⟶ two from l) = 𝟙 two := by
    apply (homEquiv' two two).injective
    have he := congrArg (j.hom.app (op ⦋0⦌)) eq
    change (j.inv ≫ j.hom).app _ _ = (j.inv ≫ j.hom).app _ _ at he
    rw [j.inv_hom_id] at he
    exact he
  let : IsSplitMono p := IsSplitMono.mk' ⟨_, hl⟩
  let t := (ObjectProperty.ι Quasicategory).map p
  have ne : SSet.yonedaEquiv.symm (show two.obj _⦋0⦌ from false) =
      SSet.yonedaEquiv.symm (show two.obj _⦋0⦌ from true) :=
    (cancel_mono t).mp (terminal.hom_ext _ _)
  exact Bool.false_ne_true (SSet.yonedaEquiv.symm.injective ne)

private theorem negative_roundtrip :
    let t := coherentNerveOnQCat.map p
    let ht : IsReedyFibration t.hom :=
      @coherentNerve_isReedyFibration_of_quasicategoryIsofibrations two.obj pt.obj
        pt.property _ hp
    ¬ (Slice.mk (K := quasicategoryInfinityCosmos) (rowZeroOnCompleteSegalSpaces.map t)
        (rowZeroOnCompleteSegalSpaces_map_quasicategoryIsofibrations t ht)).HasFiberedInitial := by
  intro t ht h
  exact negative ((coherentNerve_hasFiberedInitial_iff p hp).mpr
    ((rowZero_hasFiberedInitial_iff t ht).mpr h))

end

end LeanFormalizations.FiberedInitialTests
