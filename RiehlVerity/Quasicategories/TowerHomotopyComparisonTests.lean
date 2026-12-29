module

import RiehlVerity.Quasicategories.TowerHomotopyComparison
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The first projection alone does not detect isomorphisms

Over a terminal stage take the constant tail on the walking arrow.
The noninvertible class upstairs becomes an identity at stage zero.
-/

open CategoryTheory Limits SSet Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.TowerHomotopyComparisonTests

open Quasicategories Quasicategories.TowerHomotopyComparison

noncomputable section

private abbrev I := nerve (Fin 2)
private def stage : ℕ → SSet.{0}
  | 0 => ⊤_ SSet
  | _ + 1 => I

private def transition : (n : ℕ) → stage (n + 1) ⟶ stage n
  | 0 => terminal.from I
  | _ + 1 => 𝟙 I

private abbrev F := Functor.ofOpSequence transition
private theorem hq (n : ℕ) : (F.obj (op n)).Quasicategory := by
  cases n
  · exact (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩
  · change I.Quasicategory
    infer_instance

private theorem hp (n : ℕ) :
    quasicategoryIsofibrations (F.map (homOfLE (Nat.le_succ n)).op) := by
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  cases n
  · exact quasicategoryIsofibrations_terminal_from I
  · exact quasicategoryIsofibrations.of_isIso (𝟙 I)

private def cone : Cone F := ⟨I, NatTrans.ofOpSequence (F := (Functor.const _).obj I)
  (G := F) transition (by
    intro n
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact (Category.id_comp _).trans (Category.id_comp _).symm)⟩

private theorem tower : IsSmothering (limit.post F hoFunctor).toFunctor :=
  limit_post_isSmothering hq hp

private theorem later_stage :
    ∃ (x y : (limit F).HomotopyCategory) (t : x ⟶ y),
      IsIso ((mapHomotopyCategory (limit.π F (op 0))).map t) ∧
      ¬ IsIso ((limit.post F hoFunctor).toFunctor.map t) := by
  let e := nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  let a := HomotopyCategory.homMk e
  let f := limit.lift F cone
  let t := (mapHomotopyCategory f).map a
  have fac (n : ℕ) : mapHomotopyCategory f ⋙ mapHomotopyCategory (limit.π F (op n)) =
      mapHomotopyCategory (cone.π.app (op n)) :=
    congrArg Cat.Hom.toFunctor ((hoFunctor.map_comp f _).symm.trans
      (congrArg hoFunctor.map (limit.lift_π cone (op n))))
  refine ⟨_, _, t, ?_, ?_⟩
  · change IsIso ((mapHomotopyCategory f ⋙ mapHomotopyCategory (limit.π F (op 0))).map a)
    rw [fac]
    change IsIso ((mapHomotopyCategory (terminal.from I)).map a)
    let : (⊤_ SSet.{0}).KanComplex := by
      refine (HomotopicalAlgebra.isFibrant_iff _).2 ?_
      rw [show terminal.from (⊤_ SSet.{0}) = 𝟙 _ from terminal.hom_ext _ _]
      infer_instance
    apply (edge_mem_equivalenceCore_iff_isIso_homMk (e.map (terminal.from I))).mp
    exact range_le_equivalenceCore_of_kanComplex (𝟙 (⊤_ SSet.{0})) _
      ⟨(e.map (terminal.from I)).edge, rfl⟩
  · intro ht
    let := tower.reflectsIsomorphisms
    have h := (isIso_iff (limit.isLimit F) hq hp t).mp (isIso_of_reflects_iso t
      (limit.post F hoFunctor).toFunctor) 1
    change IsIso ((mapHomotopyCategory f ⋙ mapHomotopyCategory (limit.π F (op 1))).map a) at h
    rw [fac] at h
    change IsIso ((hoFunctor.map (𝟙 I)).toFunctor.map a) at h
    rw [hoFunctor.map_id] at h
    change IsIso a at h
    obtain ⟨b, _⟩ := exists_edge_of_homotopyCategory_hom (X := I) (inv a)
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv b))

end

end LeanFormalizations.TowerHomotopyComparisonTests
