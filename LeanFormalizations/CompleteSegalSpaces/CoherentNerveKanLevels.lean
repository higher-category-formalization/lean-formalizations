module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMatching
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidCore
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Vertical Kan levels of the coherent nerve

The equivalence-core comparison lets the vertical singular functor send
quasicategory isofibrations to ordinary Kan fibrations. It preserves terminal
objects, so the singularization of every quasicategory is Kan. The
weighted-limit comparison applies this fact to the simplicial exponential
at any horizontal weight, including each standard simplex.

The weights and the coherent nerve are those of Riehl–Verity E.2.1(i) and
E.2.2(ii). The argument uses the Kan equivalence core described before
Corollary 1.1.16.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

open SSet LeanFormalizations.Quasicategories

/-- The vertical ordinal-groupoid singular functor sends an isofibration with
quasicategory base to an ordinary Kan fibration. -/
theorem ordinalGroupoidSingular_fibration_of_quasicategoryIsofibrations
    {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y) (hq : quasicategoryIsofibrations q) :
    Fibration (ordinalGroupoidSingular.map q) := by
  let : Fibration (equivalenceCoreMap q) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations q hq
  let e : Arrow.mk (ordinalGroupoidSingular.map (equivalenceCoreMap q)) ≅
      Arrow.mk (ordinalGroupoidSingular.map q) :=
    Arrow.isoMk (equivalenceCoreSingularIso.app X) (equivalenceCoreSingularIso.app Y)
      (equivalenceCoreSingularIso.hom.naturality q).symm
  rw [HomotopicalAlgebra.fibration_iff]
  exact ((fibrations SSet).arrow_mk_iso_iff e).1
    ((HomotopicalAlgebra.fibration_iff _).1 (ordinalGroupoidSingular_fibration_of_fibration))

/-- Vertical ordinal-groupoid singularization of a quasicategory is a Kan complex. -/
theorem kanComplex_ordinalGroupoidSingular_of_quasicategory
    (A : SSet.{u}) [A.Quasicategory] : (ordinalGroupoidSingular.obj A).KanComplex := by
  let : IsIso (terminal.from (⊤_ SSet.{u})) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  let : (⊤_ SSet.{u}).Quasicategory := (quasicategory_iff_innerFibration _).2
    ((innerFibration_iff _).2 (innerFibrations.of_isIso _))
  let := ordinalGroupoidAdjunction.{u}.rightAdjoint_preservesLimits
  have hTerminal : IsTerminal (ordinalGroupoidSingular.{u}.obj (⊤_ SSet.{u})) :=
    terminalIsTerminal.isTerminalObj ordinalGroupoidSingular
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal
    (ordinalGroupoidSingular.map (terminal.from A)) hTerminal).2
    (ordinalGroupoidSingular_fibration_of_quasicategoryIsofibrations _
      (quasicategoryIsofibrations_terminal_from A))

/-- Every horizontal weighted limit of the coherent nerve of a quasicategory is Kan. -/
theorem coherentNerve_weightedLimit_kanComplex (A K : SSet.{u}) [A.Quasicategory] :
    (horizontalWeightedLimit (coherentNerve.obj A) K).KanComplex := by
  let : (ordinalGroupoidSingular.obj ((ihom K).obj A)).KanComplex :=
    kanComplex_ordinalGroupoidSingular_of_quasicategory _
  exact isFibrant_of_fibration (coherentNerveWeightedLimitIso K A).hom

/-- Each horizontal level of the coherent nerve of a quasicategory is vertically Kan. -/
theorem coherentNerve_level_kanComplex (A : SSet.{u}) [A.Quasicategory] (n : ℕ) :
    ((coherentNerve.obj A).obj (op ⦋n⦌)).KanComplex := by
  let : (horizontalWeightedLimit (coherentNerve.obj A) (Δ[n] : SSet.{u})).KanComplex :=
    coherentNerve_weightedLimit_kanComplex A Δ[n]
  exact isFibrant_of_fibration (horizontalWeightedLimitStdSimplex (coherentNerve.obj A) n).inv

-- The directed walking arrow has Kan coherent nerve levels.
example : ((coherentNerve.obj (nerve (Fin 2) : SSet.{0})).obj (op ⦋1⦌)).KanComplex :=
  coherentNerve_level_kanComplex _ 1

-- A singular horn lifts over the coherent forward edge under a product projection.
example (i : Fin 2) :
    let Y := coherentIso.{0}
    let P := nerve (Fin 2)
    let X := Y ⨯ P
    let q : X ⟶ Y := prod.fst
    let d : Y ⟶ X := prod.lift (𝟙 Y) (SSet.const (nerveEquiv.symm (0 : Fin 2)))
    let b : (Δ[1] : SSet.{0}) ⟶ ordinalGroupoidSingular.obj Y :=
      SSet.yonedaEquiv.symm ordinalGroupoidOneIso.hom
    let a := (horn 1 i).ι ≫ b ≫ ordinalGroupoidSingular.map d
    ∃ l : (Δ[1] : SSet.{0}) ⟶ ordinalGroupoidSingular.obj X,
      (horn 1 i).ι ≫ l = a ∧ l ≫ ordinalGroupoidSingular.map q = b := by
  let Y := coherentIso.{0}
  let P := nerve (Fin 2)
  let X := Y ⨯ P
  let q : X ⟶ Y := prod.fst
  let d : Y ⟶ X := prod.lift (𝟙 Y) (SSet.const (nerveEquiv.symm (0 : Fin 2)))
  let b : (Δ[1] : SSet.{0}) ⟶ ordinalGroupoidSingular.obj Y :=
    SSet.yonedaEquiv.symm ordinalGroupoidOneIso.hom
  let a := (horn 1 i).ι ≫ b ≫ ordinalGroupoidSingular.map d
  change ∃ l : (Δ[1] : SSet.{0}) ⟶ ordinalGroupoidSingular.obj X,
    (horn 1 i).ι ≫ l = a ∧ l ≫ ordinalGroupoidSingular.map q = b
  have hq : quasicategoryIsofibrations q :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' Y P).flip
      (quasicategoryIsofibrations_terminal_from P)
  have hSection : d ≫ q = 𝟙 Y := by simp [d, q]
  have hSingSection : ordinalGroupoidSingular.map d ≫ ordinalGroupoidSingular.map q = 𝟙 _ := by
    rw [← Functor.map_comp, hSection]
    exact ordinalGroupoidSingular.map_id Y
  let sq : CommSq a (horn 1 i).ι (ordinalGroupoidSingular.map q) b := ⟨by
    simp only [a, Category.assoc, hSingSection, Category.comp_id]⟩
  let : Fibration (ordinalGroupoidSingular.map q) :=
    ordinalGroupoidSingular_fibration_of_quasicategoryIsofibrations q hq
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end LeanFormalizations.CompleteSegalSpaces
