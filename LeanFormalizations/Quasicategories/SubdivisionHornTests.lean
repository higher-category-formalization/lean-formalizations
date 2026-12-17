module

import LeanFormalizations.Quasicategories.SubdivisionHorn

/-! A subdivided triangle distinguishes the omitted facet from the whole simplex. -/

open CategoryTheory Opposite PartialOrder SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev Vertex := ULift.{0} (Fin 3)

private def subset (V : Finset (Fin 3)) (h : V.Nonempty) : NonemptyFiniteChains Vertex where
  finset := V.map ⟨ULift.up, ULift.up_injective⟩
  nonempty := h.map
  comparable a b := le_total a.val b.val

private def singletonZero := subset {0} (by simp)
private def retainedFacet := subset {0, 1} (by simp)
private def omittedFacet := subset {1, 2} (by simp)
private def whole := subset {0, 1, 2} (by simp)

private def flagVertex (s : NonemptyFiniteChains Vertex) :
    (SimplexCategory.sd.{0}.obj ⦋2⦌) _⦋0⦌ := ComposableArrows.mk₀ s

example : flagVertex retainedFacet ∈ (subdivisionHorn 2 0).obj (op ⦋0⦌) :=
  (mem_subdivisionHorn_iff _).2 ⟨2, by decide, by
    change ULift.up (2 : Fin 3) ∉ retainedFacet.finset
    simp [retainedFacet, subset]⟩

example : flagVertex omittedFacet ∉ (subdivisionHorn 2 0).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨j, hj, h⟩ := (mem_subdivisionHorn_iff _).1 h
  change ULift.up j ∉ omittedFacet.finset at h
  fin_cases j <;> simp_all [omittedFacet, subset]

example : flagVertex whole ∉ (subdivisionHorn 2 0).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨j, _, h⟩ := (mem_subdivisionHorn_iff _).1 h
  change ULift.up j ∉ whole.finset at h
  fin_cases j <;> simp_all [whole, subset]

example : flagVertex omittedFacet ∈ (subdivisionBoundary 2).obj (op ⦋0⦌) :=
  (mem_subdivisionBoundary_iff _).2 ⟨0, by
    change ULift.up (0 : Fin 3) ∉ omittedFacet.finset
    simp [omittedFacet, subset]⟩

private def retainedChain : (SimplexCategory.sd.{0}.obj ⦋2⦌) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE (show singletonZero ≤ retainedFacet from by
    simp [singletonZero, retainedFacet, subset]))

example : retainedChain.obj 0 ≠ retainedChain.obj 1 := by
  intro h
  have h₁ : ULift.up (1 : Fin 3) ∈ (retainedChain.obj 1).finset := by
    change ULift.up (1 : Fin 3) ∈ retainedFacet.finset
    simp [retainedFacet, subset]
  have h₀ : ULift.up (1 : Fin 3) ∉ (retainedChain.obj 0).finset := by
    change ULift.up (1 : Fin 3) ∉ singletonZero.finset
    simp [singletonZero, subset]
  exact h₀ (h.symm ▸ h₁)

private def retainedChainInHorn : (subdivisionHorn 2 0).toSSet _⦋1⦌ :=
  ⟨retainedChain, (mem_subdivisionHorn_iff _).2
    ⟨2, by decide, by
      change ULift.up (2 : Fin 3) ∉ retainedFacet.finset
      simp [retainedFacet, subset]⟩⟩

-- The actual subdivision map recovers this two-element chain across the advertised isomorphism.
example :
    ((SSet.sd.map (SSet.horn 2 0).ι ≫ (SSet.stdSimplex.sdIso.app ⦋2⦌).hom).app (op ⦋1⦌))
      (((sdHornIso 2 0).inv.app (op ⦋1⦌)) retainedChainInHorn) = retainedChain := by
  have h : (sdHornIso.{0} 2 0).inv ≫
      (SSet.sd.map (SSet.horn 2 0).ι ≫ (SSet.stdSimplex.sdIso.app ⦋2⦌).hom) =
        (subdivisionHorn 2 0).ι := by
    rw [← sdHornIso_hom_ι, Iso.inv_hom_id_assoc]
  exact congrArg (fun f ↦ f.app (op ⦋1⦌) retainedChainInHorn) h

end

end LeanFormalizations.Quasicategories
