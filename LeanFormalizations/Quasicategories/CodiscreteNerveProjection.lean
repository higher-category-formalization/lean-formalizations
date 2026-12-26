/-
Copyright (c) 2026 The Lean Formalizations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Lean Formalizations contributors
-/
module

public import LeanFormalizations.Quasicategories.CodiscreteNerveVertexLabels
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Trivial Kan fibrations from codiscrete nerves

The terminal map of a nonempty codiscrete nerve lifts against monomorphisms by
extending vertex assignments. This generalizes the lifting proof for the
walking coherent isomorphism. Pulling back the terminal map shows that the
projection from a product with such a nerve is a trivial Kan fibration. This
gives the cofinal projection used in the proof of HTT Proposition 5.3.1.18.
-/

public section

open CategoryTheory Limits MorphismProperty CartesianMonoidalCategory Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace SSet

/-- The terminal map of a nonempty codiscrete nerve lifts against all monomorphisms. -/
theorem rlp_terminal_from_nerveCodiscrete (D : Type u) [Nonempty D] :
    (monomorphisms SSet.{u}).rlp (terminal.from (nerve (Codiscrete D))) := by
  intro X Y i hi
  let : Mono i := hi
  constructor
  intro f g sq
  let vertices := codiscreteNerveHomEquivVertices X D f
  let extended := Function.extend (i.app (op ⦋0⦌)) vertices
    (fun _ ↦ Codiscrete.mk (Classical.choice ‹Nonempty D›))
  refine CommSq.HasLift.mk' ⟨(codiscreteNerveHomEquivVertices Y D).symm extended, ?_,
    terminal.hom_ext _ _⟩
  apply (codiscreteNerveHomEquivVertices X D).injective
  funext x
  rw [codiscreteNerveHomEquivVertices_comp_apply, Equiv.apply_symm_apply]
  exact (injective_of_mono (i.app (op ⦋0⦌))).extend_apply vertices _ x

/-- Projection from the product with a nonempty codiscrete nerve is a trivial Kan fibration. -/
theorem trivialKanFibration_fst_nerveCodiscrete (C : SSet.{u}) (D : Type u) [Nonempty D] :
    modelCategoryQuillen.I.rlp (fst C (nerve (Codiscrete D))) := by
  rw [← rlp_monomorphisms]
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    ((IsPullback.of_isLimit_binaryFan_of_isTerminal
      (tensorProductIsBinaryProduct C (nerve (Codiscrete D))) terminalIsTerminal).flip)
    (rlp_terminal_from_nerveCodiscrete D)

end SSet

end
