module

import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

private def growingPath : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ SSet.coherentIso.sourceInclusion.{0}

private noncomputable def collapsePath : growingPath ⟶ (Functor.const (Fin 2)).obj (⊤_ SSet.{0}) where
  app _ := terminal.from _
  naturality _ _ _ := terminal.hom_ext _ _

-- At the final stage the projection identifies the distinct interval vertices.
example : ¬ Mono (collapsePath.app (1 : Fin 2)) := by
  intro h
  change Mono (terminal.from SSet.coherentIso.{0}) at h
  let left : (Δ[0] : SSet.{0}) ⟶ SSet.coherentIso := SSet.yonedaEquiv.symm SSet.coherentIso.x₀
  let right : (Δ[0] : SSet.{0}) ⟶ SSet.coherentIso := SSet.yonedaEquiv.symm SSet.coherentIso.x₁
  have e : left = right :=
    (cancel_mono (terminal.from SSet.coherentIso.{0})).1 (terminal.hom_ext _ _)
  have ex : SSet.coherentIso.x₀ = SSet.coherentIso.x₁ := SSet.yonedaEquiv.symm.injective e
  exact (by decide : false ≠ true) (congrArg (fun z ↦ (z.obj 0).as.down) ex)

-- The diagram grows from one vertex to the Kan walking isomorphism.
example : HasSimplicialHomotopyInverse (colimMap collapsePath) := by
  apply hasSimplicialHomotopyInverse_colimMap_of_filtered
  · intro j
    fin_cases j
    · exact kanComplex_standardPoint
    · change SSet.coherentIso.{0}.KanComplex
      apply (isFibrant_iff _).2
      exact (SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ SSet.coherentIso.rlp_terminal_from)
  · intro _
    change (⊤_ SSet.{0}).KanComplex
    let : IsIso (terminal.from (⊤_ SSet.{0})) :=
      isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
    exact (isFibrant_iff _).2 inferInstance
  · intro j
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    fin_cases j
    · change (monomorphisms SSet.{0}).rlp (terminal.from (Δ[0] : SSet.{0}))
      let : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
        isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
      exact rlp_of_isIso _ _
    · exact SSet.coherentIso.rlp_terminal_from

private def emptyComplex : SSet.{0} := (Functor.const _).obj PEmpty

private theorem emptyComplex_kan : emptyComplex.KanComplex := by
  apply (isFibrant_iff _).2
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B h hh
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hh
  obtain ⟨n, ⟨i⟩⟩ := hh
  constructor
  intro top _ _
  obtain ⟨j, hj⟩ := exists_ne i
  have hi : SSet.stdSimplex.obj₀Equiv.symm i ∈
      (SSet.horn.{0} (n + 1) i).obj (op ⦋0⦌) := by
    apply SSet.face_le_horn j i hj
    rw [SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff]
    simpa using Ne.symm hj
  exact (top.app (op ⦋0⦌) ⟨_, hi⟩ : PEmpty).elim

-- The map from the constant empty diagram to the constant point diagram
-- fails the pointwise equivalence condition, although both are Kan diagrams.
example : emptyComplex.KanComplex ∧ (Δ[0] : SSet.{0}).KanComplex ∧
    ¬ HasSimplicialHomotopyInverse (colimMap ((Functor.const (Fin 2)).map
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : emptyComplex ⟶ Δ[0]))) := by
  refine ⟨emptyComplex_kan, kanComplex_standardPoint, ?_⟩
  rintro ⟨g, _, _⟩
  let F := (Functor.const (Fin 2)).obj emptyComplex
  let G := (Functor.const (Fin 2)).obj (Δ[0] : SSet.{0})
  let impossible : (Δ[0] : SSet.{0}) ⟶ emptyComplex :=
    colimit.ι G 0 ≫ g ≫ colimit.desc F (constCocone (Fin 2) emptyComplex)
  exact (impossible.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) : PEmpty).elim

end LeanFormalizations.Quasicategories
