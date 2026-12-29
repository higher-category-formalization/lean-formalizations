module

import LeanFormalizations.Quasicategories.KanProductComparison
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

open CategoryTheory Limits HomotopicalAlgebra SSet MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

-- A genuinely empty fan at an index universe larger than the simplicial sets.
private def emptyFan : Fan (fun _ : PEmpty.{2} ↦ (⊤_ SSet.{0})) :=
  Fan.mk (⊤_ SSet.{0}) (fun i ↦ i.elim)

private def emptyLimit : IsLimit emptyFan :=
  Fan.IsLimit.mk emptyFan (fun s ↦ terminal.from s.pt)
    (fun _ i ↦ i.elim) (fun s m _ ↦ show m = terminal.from s.pt from terminal.hom_ext _ _)

example : emptyFan.pt.KanComplex := kanComplex_of_limit_fan emptyLimit (fun i ↦ i.elim)

example : Fibration (𝟙 emptyFan.pt) :=
  fibration_of_limit_fans emptyLimit emptyLimit _ (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)

example : HasSimplicialHomotopyInverse (𝟙 emptyFan.pt) :=
  hasSimplicialHomotopyInverse_of_limit_fans emptyLimit emptyLimit _
    (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)

-- The true coordinate has two distinct vertices. The map on products collapses
-- this factor to the terminal simplicial set, so the comparison is nonidentity.
private def testX (b : Bool) : SSet.{0} :=
  if b then nerve (Codiscrete Bool) else ⊤_ SSet.{0}

private def testY (_ : Bool) : SSet.{0} := ⊤_ SSet.{0}

private def testG (b : Bool) : testX b ⟶ testY b := terminal.from _

private theorem testRlp (b : Bool) : (monomorphisms SSet.{0}).rlp (testG b) := by
  cases b
  · change (monomorphisms SSet.{0}).rlp (terminal.from (⊤_ SSet.{0}))
    rw [show terminal.from (⊤_ SSet.{0}) = 𝟙 _ from terminal.hom_ext _ _]
    exact rlp_of_isIso _ _
  · exact SSet.rlp_terminal_from_nerveCodiscrete Bool

private theorem testFib (b : Bool) : Fibration (testG b) := by
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (testRlp b))

private def testMap : (∏ᶜ testX) ⟶ (∏ᶜ testY) :=
  Fan.IsLimit.lift (productIsProduct testY) (fun i ↦ Pi.π testX i ≫ testG i)

example : Fibration testMap :=
  fibration_of_limit_fans (productIsProduct testX) (productIsProduct testY)
    testMap testG (Fan.IsLimit.fac _ _) testFib

example : HasSimplicialHomotopyInverse testMap :=
  hasSimplicialHomotopyInverse_of_limit_fans (productIsProduct testX) (productIsProduct testY)
    testMap testG (Fan.IsLimit.fac _ _) (fun b ↦ hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (testRlp b))

example : (∏ᶜ testX).KanComplex :=
  kanComplex_of_limit_fan (productIsProduct testX) (fun b ↦ (isFibrant_iff _).2 (testFib b))

example : List Lean.Name := [``fibration_of_limit_fans, ``kanComplex_of_limit_fan,
  ``hasSimplicialHomotopyInverse_of_limit_fans]
