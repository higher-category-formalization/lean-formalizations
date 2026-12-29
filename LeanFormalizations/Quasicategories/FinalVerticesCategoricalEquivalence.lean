module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.ContravariantSliceExistence
public import LeanFormalizations.Quasicategories.FinalVertices
import LeanFormalizations.Quasicategories.FinalObjectCriteria

/-!
# The full space of final vertices

Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 4.3.13.
The existing full subcomplex on boundary-final vertices has precisely the
simplices whose vertices are final in the contravariant model sense.
Its actual map to the standard point is a categorical equivalence
when the subcomplex is nonempty.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories
open RightFibrationCategory.Contravariant

/-- Membership in the actual full subcomplex tests each actual vertex
using Cisinski's contravariant-model finality. -/
theorem mem_finalVertices_iff_isFinalInContravariantModels {X : SSet.{u}}
    [X.Quasicategory] {d : SimplexCategoryᵒᵖ} (s : X.obj d) :
    s ∈ (finalVertices X).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop,
        IsFinalInContravariantModels (SSet.const (X.map v.op s) : Δ[0] ⟶ X) := by
  change (∀ v : ⦋0⦌ ⟶ d.unop, IsFinal X (X.map v.op s)) ↔ _
  refine forall_congr' fun v ↦ ?_
  let y := X.map v.op s
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const y
  let : Mono p := stdSimplex.isTerminalObj₀.mono_from p
  exact ((finalObjectCriteria_tfae y).out 6 1).trans
    (rightAnodyne_iff_isFinalInContravariantModels p)

private theorem kanComplex_botSubcomplex (X : SSet.{u}) :
    ((⊥ : X.Subcomplex) : SSet.{u}).KanComplex := by
  change HomotopicalAlgebra.Fibration (terminal.from ((⊥ : X.Subcomplex) : SSet.{u}))
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B f hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  constructor
  intro top _ _
  obtain ⟨j, hj⟩ := exists_ne i
  have hv : stdSimplex.obj₀Equiv.symm i ∈ (SSet.horn.{u} (n + 1) i).obj (op ⦋0⦌) := by
    apply SSet.face_le_horn j i hj
    rw [stdSimplex.obj₀Equiv_symm_mem_face_iff]
    simpa using Ne.symm hj
  exact (top.app (op ⦋0⦌) ⟨_, hv⟩).property.elim

/-- The full simplicial subcomplex of final vertices is Kan. It is empty
or its map to the standard point is a categorical equivalence. -/
theorem finalVertices_kanComplex_and_eq_bot_or_categoricalEquivalence_point (X : SSet.{u}) :
    let F : SSet.{u} := finalVertices X
    F.KanComplex ∧
      (finalVertices X = ⊥ ∨ categoricalEquivalences (stdSimplex.isTerminalObj₀.from F)) := by
  rcases finalVertices_eq_bot_or_contractibleKan X with h | ⟨hKan, hLift⟩
  · exact ⟨h ▸ kanComplex_botSubcomplex X, Or.inl h⟩
  · let F : SSet.{u} := finalVertices X
    let e := terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
    have eq : stdSimplex.isTerminalObj₀.from F = terminal.from F ≫ e.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    refine ⟨hKan, Or.inr ?_⟩
    change categoricalEquivalences (stdSimplex.isTerminalObj₀.from F)
    rw [eq]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalence_of_rlp_monomorphisms hLift) (categoricalEquivalences.of_isIso _)

end LeanFormalizations.Quasicategories
