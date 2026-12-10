import test.RelativeSectionRestriction

/-!
# Kan relative section spaces for Issue 2

The pinned Mathlib internal-hom theorem applies to Kan fibrations. The two horn
families together give that hypothesis. The empty simplicial set over a point
also gives a negative test for both section-based cofinality predicates.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open HomotopicalAlgebra MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen

theorem fibrationOfBothHornFamilies {D E : SSet.{u}} (p : E ⟶ D)
    (hR : RightFibrationLifting p) (hL : LeftFibrationLifting p) : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro X Y j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  by_cases hi : 0 < i
  · exact hR n i hi
  · apply hL n i
    change i.val < n + 1
    change ¬ 0 < i.val at hi
    omega

/-- Over an arbitrary base, the relative mapping object of a Kan fibration is Kan. -/
theorem relativeSectionsKanOfFibration {A D E : SSet.{u}} (p : E ⟶ D)
    [Fibration p] (f : A ⟶ D) : SSet.KanComplex (relativeSections p f) := by
  let : SSet.KanComplex (𝟙_ SSet.{u}) := by
    have : IsIso (terminal.from (𝟙_ SSet.{u})) :=
      isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit terminalIsTerminal _
    apply (isFibrant_iff _).2
    infer_instance
  let : (fibrations SSet.{u}).IsStableUnderBaseChange := by
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    infer_instance
  exact isFibrant_of_fibration (pullback.snd ((ihom A).map p) (mapVertex f))

theorem relativeSectionsKanOfBothHornFamilies {A D E : SSet.{u}} (p : E ⟶ D)
    (hR : RightFibrationLifting p) (hL : LeftFibrationLifting p) (f : A ⟶ D) :
    SSet.KanComplex (relativeSections p f) := by
  let : Fibration p := fibrationOfBothHornFamilies p hR hL
  exact relativeSectionsKanOfFibration p f

/-- The inclusion of the empty subcomplex into the point. -/
abbrev emptyPointMap : (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet ⟶ Δ[0] :=
  SSet.Subcomplex.ι ⊥

private theorem emptyOverPointKan :
    SSet.KanComplex (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet := by
  rw [SSet.KanComplex, isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  intro X Y j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro a _ _
  let j : Fin (n + 2) := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    by_cases hi : i = 0
    · simp [j, hi]
    · simpa [j, hi] using Ne.symm hi
  let v := (SSet.horn.ι i j hji).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact (a.app (op ⦋0⦌) v).property.elim

open LeanFormalizations.Quasicategories in
/-- The identity of the empty set gives a relative section, while the empty
projection has no section over the point. -/
theorem emptyPointRestrictionHasNoReverseMap :
    IsEmpty (relativeSections emptyPointMap.{u} emptyPointMap ⟶ sectionSpace emptyPointMap) := by
  constructor
  intro g
  let t := SSet.stdSimplex.isTerminalObj₀
  let E := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet
  let e := sectionsOverTerminalIso t emptyPointMap emptyPointMap
  let e' := sectionsOverTerminalIso t emptyPointMap (𝟙 (Δ[0] : SSet.{u}))
  let v := e.inv.app (op ⦋0⦌) (homEquivIhomObj₀ E E (𝟙 E))
  let a := (homEquivIhomObj₀ (Δ[0] : SSet.{u}) E).symm
    (e'.hom.app (op ⦋0⦌) (g.app (op ⦋0⦌) v))
  exact (a.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)).property.elim

theorem emptyPointNeitherCofinalBySections :
    ¬ RightCofinalBySections emptyPointMap.{u} ∧ ¬ LeftCofinalBySections emptyPointMap.{u} := by
  let : SSet.KanComplex (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet := emptyOverPointKan
  obtain ⟨hR, hL⟩ := terminalProjectionRightAndLeft SSet.stdSimplex.isTerminalObj₀ emptyPointMap.{u}
  exact ⟨fun h => emptyPointRestrictionHasNoReverseMap.false (h _ hR).choose,
    fun h => emptyPointRestrictionHasNoReverseMap.false (h _ hL).choose⟩

#print axioms relativeSectionsKanOfBothHornFamilies
#print axioms emptyPointNeitherCofinalBySections

end HCF.RelativeSectionRestriction
