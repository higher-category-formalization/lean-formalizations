module

public import LeanFormalizations.Quasicategories.SubdivisionLastVertex
public import Mathlib.Order.Preorder.Finite

/-!
# The modified maximum on nested subdivision flags

In [Kerodon, Proposition 3.3.6.9](https://kerodon.net/tag/00ZK), the maximum of a nonempty
subset is replaced by the horn index on the full simplex and on the missing facet.
Taking the set of modified maxima of a flag is monotone for inclusion and lands in the
poset of subsets that occur in the subdivided horn.
-/

@[expose] public section

open PartialOrder
open scoped Classical

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {n : ℕ}

/-- On each subset of a positive-dimensional simplex, take the ordinary maximum
when the subset lies in the horn and take the horn index otherwise. -/
def subdivisionHornModifiedMaximum (i : Fin (n + 2))
    (S : NonemptyFiniteChains (ULift.{u} (Fin (n + 2)))) : ULift.{u} (Fin (n + 2)) :=
  if ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ S.finset then
    subdivisionMaximum (n + 1) S
  else
    ULift.up i

/-- On horn subsets, the modified maximum is the last vertex. -/
theorem subdivisionHornModifiedMaximum_of_omits (i : Fin (n + 2))
    (S : NonemptyFiniteChains (ULift.{u} (Fin (n + 2))))
    (h : ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ S.finset) :
    subdivisionHornModifiedMaximum i S = subdivisionMaximum (n + 1) S :=
  ite_eq_left h

/-- The subsets outside the horn are exactly the full simplex and the missing facet. -/
theorem subdivisionHorn_not_omits_iff (i : Fin (n + 2))
    (S : NonemptyFiniteChains (ULift.{u} (Fin (n + 2)))) :
    (¬ ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ S.finset) ↔
      S.finset = Finset.univ ∨ S.finset = Finset.univ.erase (ULift.up i) := by
  constructor
  · intro h
    have hm (j : Fin (n + 2)) (hj : j ≠ i) : ULift.up j ∈ S.finset := by
      by_contra hmem
      exact h ⟨j, hj, hmem⟩
    by_cases hi : ULift.up i ∈ S.finset
    · left
      apply Finset.ext
      rintro ⟨j⟩
      simp only [Finset.mem_univ, iff_true]
      by_cases hj : j = i
      · exact hj ▸ hi
      · exact hm j hj
    · right
      apply Finset.ext
      rintro ⟨j⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hmem heq => hi (heq ▸ hmem),
        fun hj => hm j (fun heq => hj (congrArg ULift.up heq))⟩
  · rintro (hS | hS) ⟨j, hj, hnot⟩
    · exact hnot (hS ▸ Finset.mem_univ _)
    · exact hnot (hS ▸ Finset.mem_erase.mpr ⟨fun h => hj (congrArg ULift.down h), Finset.mem_univ _⟩)

/-- On the full simplex and the missing facet, the modified maximum is the horn index. -/
theorem subdivisionHornModifiedMaximum_of_exceptional (i : Fin (n + 2))
    (S : NonemptyFiniteChains (ULift.{u} (Fin (n + 2))))
    (h : S.finset = Finset.univ ∨ S.finset = Finset.univ.erase (ULift.up i)) :
    subdivisionHornModifiedMaximum i S = ULift.up i :=
  ite_eq_right ((subdivisionHorn_not_omits_iff i S).mpr h)

/-- The set of modified maxima of a nested flag, ordered by inclusion. -/
def subdivisionHornModifiedFlagMap (i : Fin (n + 2)) :
    NonemptyFiniteChains (NonemptyFiniteChains (ULift.{u} (Fin (n + 2)))) →o
      NonemptyFiniteChains (ULift.{u} (Fin (n + 2))) where
  toFun F :=
    { finset := F.finset.image (subdivisionHornModifiedMaximum i)
      nonempty := F.nonempty.image _
      comparable := fun a b => le_total a.val b.val }
  monotone' _ _ h := Finset.image_subset_image h

@[simp]
theorem mem_subdivisionHornModifiedFlagMap (i : Fin (n + 2))
    (F : NonemptyFiniteChains (NonemptyFiniteChains (ULift.{u} (Fin (n + 2)))))
    (x : ULift.{u} (Fin (n + 2))) :
    x ∈ (subdivisionHornModifiedFlagMap i F).finset ↔
      ∃ S ∈ F.finset, subdivisionHornModifiedMaximum i S = x :=
  Finset.mem_image

/-- The modified maxima omit a vertex other than the horn index. -/
theorem subdivisionHornModifiedFlagMap_omits (i : Fin (n + 2))
    (F : NonemptyFiniteChains (NonemptyFiniteChains (ULift.{u} (Fin (n + 2))))) :
    ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ (subdivisionHornModifiedFlagMap i F).finset := by
  let good := F.finset.filter fun S => ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ S.finset
  by_cases h : good.Nonempty
  · obtain ⟨A, hA⟩ := good.exists_maximal h
    obtain ⟨hAF, j, hj, hAj⟩ := Finset.mem_filter.mp hA.1
    refine ⟨j, hj, ?_⟩
    intro hjF
    obtain ⟨S, hSF, hSj⟩ := (mem_subdivisionHornModifiedFlagMap i F _).mp hjF
    by_cases hS : ∃ k : Fin (n + 2), k ≠ i ∧ ULift.up k ∉ S.finset
    · have hSA : S ≤ A := (F.comparable ⟨S, hSF⟩ ⟨A, hAF⟩).elim id
        (hA.2 (Finset.mem_filter.mpr ⟨hSF, hS⟩))
      rw [subdivisionHornModifiedMaximum_of_omits i S hS] at hSj
      exact hAj (hSA (hSj ▸ Finset.max'_mem S.finset S.nonempty))
    · have hs : subdivisionHornModifiedMaximum i S = ULift.up i := ite_eq_right hS
      exact hj (congrArg ULift.down (hSj.symm.trans hs))
  · obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨j, hj, ?_⟩
    intro hjF
    obtain ⟨S, hSF, hSj⟩ := (mem_subdivisionHornModifiedFlagMap i F _).mp hjF
    have hS : ¬ ∃ k : Fin (n + 2), k ≠ i ∧ ULift.up k ∉ S.finset :=
      fun hs => h ⟨S, Finset.mem_filter.mpr ⟨hSF, hs⟩⟩
    have hs : subdivisionHornModifiedMaximum i S = ULift.up i := ite_eq_right hS
    exact hj (congrArg ULift.down (hSj.symm.trans hs))

/-- On a flag of horn subsets, the image is the set of ordinary maxima. -/
theorem subdivisionHornModifiedFlagMap_eq_map (i : Fin (n + 2))
    (F : NonemptyFiniteChains (NonemptyFiniteChains (ULift.{u} (Fin (n + 2)))))
    (h : ∀ S ∈ F.finset, ∃ j : Fin (n + 2), j ≠ i ∧ ULift.up j ∉ S.finset) :
    subdivisionHornModifiedFlagMap i F = F.map (subdivisionMaximum (n + 1)) := by
  apply NonemptyFiniteChains.ext
  ext x
  simp only [mem_subdivisionHornModifiedFlagMap, NonemptyFiniteChains.mem_map_iff]
  exact exists_congr fun S => and_congr_right fun hS => by
    rw [subdivisionHornModifiedMaximum_of_omits i S (h S hS)]

end

end LeanFormalizations.Quasicategories
