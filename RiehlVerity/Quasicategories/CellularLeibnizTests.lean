module

import RiehlVerity.Quasicategories.CellularLeibniz
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The two generating weights and both triviality clauses of D.5.2
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u t w

namespace SSet.CellularLeibnizTests

variable {X Y A B : SSet.{u}} {i : X ⟶ Y} {p : A ⟶ B}

private theorem single (hi : isofibrationTests i) : isofibrationTestCells.{0,0,u} i :=
  transfiniteCompositionsOfShape_le_transfiniteCompositions _ (Fin 2) _
    ⟨.ofMem _ ((coproducts.{0} isofibrationTests).le_pushouts _
      (isofibrationTests.le_coproducts _ hi))⟩

local instance : Quasicategory (⊤_ SSet.{u}) :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩

example (Q : SSet.{u}) [Q.Quasicategory] :
    (monomorphisms SSet).rlp
      (Functor.PullbackObjObj.ofHasPullback internalHom coherentIso.sourceInclusion
        (terminal.from Q)).π :=
  rlp_monomorphisms_leibnizCotensor_of_cells (single (Or.inr ⟨()⟩))
    (quasicategoryIsofibrations_terminal_from Q) _

example :
    (monomorphisms SSet.{0}).rlp
      (Functor.PullbackObjObj.ofHasPullback internalHom Λ[2, 1].ι
        (terminal.from (nerve (Fin 2)))).π :=
  rlp_monomorphisms_leibnizCotensor_of_cells
    (single (Or.inl (.intro (n := 0) 1 (by decide) (by decide))))
    (quasicategoryIsofibrations_terminal_from _) _

example [Mono i] (hp : (monomorphisms SSet).rlp p) (sq : internalHom.PullbackObjObj i p) :
    (monomorphisms SSet).rlp sq.π := rlp_monomorphisms_leibnizCotensor hp sq

variable [B.Quasicategory] (hp : quasicategoryIsofibrations p)
include hp

example [Mono i] (sq : (curriedTensor SSet).PushoutObjObj i coherentIso.sourceInclusion) :
    HasLiftingProperty sq.ι p := hasLiftingProperty_pushoutProduct_coherentSource hp sq

example [Mono i] (sq : internalHom.PullbackObjObj i p)
    (h : (monomorphisms SSet).rlp p ∨ isofibrationTestCells.{w,t,u} i) :
    quasicategoryIsofibrations sq.π ∧ (monomorphisms SSet).rlp sq.π :=
  ⟨quasicategoryIsofibrations_leibnizCotensor hp sq,
    rlp_monomorphisms_leibnizCotensor_of_trivial_or_cells hp h sq⟩

end SSet.CellularLeibnizTests
