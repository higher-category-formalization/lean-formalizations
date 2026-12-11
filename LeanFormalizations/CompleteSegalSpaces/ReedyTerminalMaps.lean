module

public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting

import LeanFormalizations.CompleteSegalSpaces.ReedyCotensor
import LeanFormalizations.CompleteSegalSpaces.ModelComparison
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Terminal maps and composition of Reedy fibrations

A terminal target has terminal horizontal weighted limits. Its relative
restriction to a boundary therefore has the same fibration test as the
source's absolute restriction. For complete Segal spaces, this makes
the selected terminal projection a Reedy fibration. The exterior
right lifting description gives the isomorphism and composition
clauses of Riehl–Verity, *Elements of ∞-Category Theory*, 1.2.1 and E.2.2.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Every isomorphism of simplicial spaces is a Reedy fibration. -/
theorem isReedyFibration_of_isIso {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) [IsIso f] :
    IsReedyFibration f :=
  (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp f).2
    (reedyGeneratingTrivialCofibrations.rlp_of_isIso f)

/-- The composite of two Reedy fibrations is a Reedy fibration. -/
theorem isReedyFibration_comp {X Y Z : BisimplicialSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsReedyFibration f) (hg : IsReedyFibration g) : IsReedyFibration (f ≫ g) := by
  simp only [isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp] at hf hg ⊢
  exact reedyGeneratingTrivialCofibrations.rlp.comp_mem f g hf hg

/-- The map to any terminal simplicial space is a Reedy fibration
exactly when the source is Reedy fibrant. -/
theorem isReedyFibration_iff_isReedyFibrant_of_isTerminal {X T : BisimplicialSet.{u}}
    (hT : IsTerminal T) (f : X ⟶ T) : IsReedyFibration f ↔ IsReedyFibrant X := by
  have weightedIso {K L : SSet.{u}} (i : K ⟶ L) : IsIso (horizontalRestriction T i) :=
    isIso_of_isTerminal (hT.isTerminalObj (horizontalWeightedLimitFunctor L) T)
      (hT.isTerminalObj (horizontalWeightedLimitFunctor K) T) _
  constructor
  · intro hf n
    let i := (SSet.boundary.{u} n).ι
    let := weightedIso i
    let : Fibration (relativeHorizontalRestriction f i) :=
      (isReedyFibration_iff_relativeHorizontalRestriction_boundary f).1 hf n
    have h : Fibration (relativeHorizontalRestriction f i ≫ pullback.fst _ (horizontalRestriction T i)) :=
      inferInstance
    rw [relativeHorizontalRestriction_fst] at h
    let : Fibration (horizontalRestriction X i) := h
    change Fibration ((horizontalWeightedLimitStdSimplex X n).inv ≫ horizontalRestriction X i)
    infer_instance
  · intro hX
    apply (isReedyFibration_iff_relativeHorizontalRestriction_boundary f).2
    intro n
    let i := (SSet.boundary.{u} n).ι
    let p := pullback.fst (horizontalWeightedLimitMap f ∂Δ[n]) (horizontalRestriction T i)
    let := weightedIso i
    let : IsIso p := inferInstance
    let : Fibration (horizontalRestriction X i) :=
      horizontalRestriction_fibration_of_isReedyFibrant hX i
    have h : relativeHorizontalRestriction f i = horizontalRestriction X i ≫ inv p := by
      rw [← relativeHorizontalRestriction_fst f i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    change Fibration (relativeHorizontalRestriction f i)
    rw [h]
    infer_instance

/-- The actual map from a complete Segal space to the chosen terminal
object of the full subcategory is a Reedy fibration. -/
theorem completeSegalSpace_isReedyFibration_terminal_from (X : CompleteSegalSpace.{u}) :
    IsReedyFibration (terminal.from X).hom := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  exact (isReedyFibration_iff_isReedyFibrant_of_isTerminal
    (terminalIsTerminal.isTerminalObj I (⊤_ CompleteSegalSpace.{u})) (I.map (terminal.from X))).2 X.property.1.1

-- The coherent nerve of two successive product projections with a
-- groupoidal and a directed factor has a Reedy composite to the actual
-- terminal object. The composite equals the original source's terminal map.
set_option backward.isDefEq.respectTransparency false in
example :
    let C := nerve (Fin 2)
    let B := nerve (Fin 3) ⨯ C
    let A := SSet.coherentIso.{0} ⨯ B
    let p : A ⟶ B := prod.snd
    let q : B ⟶ C := prod.snd
    let hp : SSet.quasicategoryIsofibrations p :=
      SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
        (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso.{0})
    let hq : SSet.quasicategoryIsofibrations q :=
      SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
        (SSet.quasicategoryIsofibrations_terminal_from (nerve (Fin 3)))
    letI : SSet.InnerFibration p := ((SSet.quasicategoryIsofibrations_iff p).1 hp).1
    letI : SSet.InnerFibration q := ((SSet.quasicategoryIsofibrations_iff q).1 hq).1
    letI : SSet.Quasicategory B := SSet.quasicategory_of_innerFibration q
    let X := coherentNerveOnQCat.obj (⟨A, SSet.quasicategory_of_innerFibration p⟩ : SSet.QCat.{0})
    let Y := coherentNerveOnQCat.obj (⟨B, inferInstance⟩ : SSet.QCat.{0})
    let Z := coherentNerveOnQCat.obj (⟨C, inferInstance⟩ : SSet.QCat.{0})
    let f : X ⟶ Y := ObjectProperty.homMk (coherentNerve.map p)
    let g : Y ⟶ Z := ObjectProperty.homMk (coherentNerve.map q)
    IsReedyFibration ((f ≫ g) ≫ terminal.from Z).hom ∧
      (f ≫ g) ≫ terminal.from Z = terminal.from X ∧
      IsReedyFibrant X.obj := by
  intro C B A p q hp hq X Y Z f g
  let : SSet.InnerFibration q := ((SSet.quasicategoryIsofibrations_iff q).1 hq).1
  let : SSet.Quasicategory B := SSet.quasicategory_of_innerFibration q
  have hf : IsReedyFibration f.hom := by
    change IsReedyFibration (coherentNerve.map p)
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hp
  have hg : IsReedyFibration g.hom := by
    change IsReedyFibration (coherentNerve.map q)
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hq
  have hZ := completeSegalSpace_isReedyFibration_terminal_from Z
  have h : IsReedyFibration ((f ≫ g) ≫ terminal.from Z).hom :=
    isReedyFibration_comp (isReedyFibration_comp hf hg) hZ
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{0}
  exact ⟨h, terminalIsTerminal.hom_ext _ _,
    (isReedyFibration_iff_isReedyFibrant_of_isTerminal
      (terminalIsTerminal.isTerminalObj I (⊤_ CompleteSegalSpace.{0}))
      (I.map ((f ≫ g) ≫ terminal.from Z))).1 h⟩

-- Swapping the two different factors gives a Reedy isomorphism.
example :
    let A := coherentNerve.obj (nerve (Fin 2))
    let B := coherentNerve.obj (nerve (Fin 3))
    IsReedyFibration (Limits.prod.braiding A B).hom := by
  intro A B
  exact isReedyFibration_of_isIso (Limits.prod.braiding A B).hom

end LeanFormalizations.CompleteSegalSpaces
