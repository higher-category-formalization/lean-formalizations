module

import LeanFormalizations
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial MonoidalCategory

namespace LeanFormalizations.Quasicategories

-- The empty indexed intersection is the whole internal Hom.
example (A X : SSet.{0}) [X.Quasicategory] [IsEmpty (A _⦋0⦌)] :
    equivalenceCore ((ihom A).obj X) = ⊤ := by
  rw [equivalenceCore_ihom_eq_iInf_evaluation_preimage]
  simp

private abbrev P : SSet.{0} := Δ[0]
private abbrev Q : SSet.{0} := nerve (Fin 2)
private abbrev a : P _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev fwd : Q _⦋1⦌ := (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))).edge

-- Constant-diagram insertion followed by evaluation is the identity, so
-- the noninvertible forward arrow is still excluded in the one-point shape.
example :
    (curry (snd P Q)).app (op ⦋1⦌) fwd ∉ (equivalenceCore ((ihom P).obj Q)).obj (op ⦋1⦌) := by
  let p : Q ⟶ (ihom P).obj Q := curry (snd P Q)
  let ev := PointwiseIsomorphisms.evaluation P Q
  have hEval : p ≫ ev a = 𝟙 Q := by
    change p ≫ PointwiseIsomorphisms.evaluation P Q a = 𝟙 Q
    rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift, SSet.comp_const,
      Category.comp_id]
    have hLift : lift (SSet.const a) p = lift (SSet.const a) (𝟙 Q) ≫ (P ◁ p) := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [hLift, Category.assoc, ← uncurry_eq]
    simp [p]
  intro h
  change p.app (op ⦋1⦌) fwd ∈ (equivalenceCore ((ihom P).obj Q)).obj (op ⦋1⦌) at h
  have he : ∀ b : P _⦋0⦌, (ev b).app (op ⦋1⦌) (p.app (op ⦋1⦌) fwd) ∈
      (equivalenceCore Q).obj (op ⦋1⦌) := by
    simpa only [equivalenceCore_ihom_eq_iInf_evaluation_preimage, Subfunctor.iInf_obj,
      Set.mem_iInter, Subcomplex.preimage_obj, Set.mem_preimage, ev] using h
  have hm := he a
  change (p ≫ ev a).app (op ⦋1⦌) fwd ∈ (equivalenceCore Q).obj (op ⦋1⦌) at hm
  rw [hEval] at hm
  obtain ⟨i⟩ := edge_mem_equivalenceCore_iff.mp hm
  let j : (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))).InvStruct := i.ofEq rfl
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv j.inv))

end LeanFormalizations.Quasicategories
