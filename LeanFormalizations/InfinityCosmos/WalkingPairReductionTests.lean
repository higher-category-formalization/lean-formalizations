module

import LeanFormalizations.InfinityCosmos.WalkingPairReduction

namespace LeanFormalizations.WalkingPairReductionTests

open WalkingAdjunction.PairReduction Relation

theorem overlap (a : Nat) :
    Step [a, a, a] [a] ∧ ReflTransGen Step [a, a, a] [a] ∧ Normal [a] :=
  ⟨.cancel _ _, .single (.cons _ (.cancel _ _)), fun _ e ↦ by
    cases e with
    | cons _ h => cases h⟩

theorem cascade : ReflTransGen Step [0, 1, 2, 2, 1, 3] [0, 3] ∧ Normal [0, 3] :=
  (unique_normal _ _).mpr (by decide)

theorem repetitions :
    reduce [0, 0, 0, 0, 1, 1, 1, 2, 2] = [1] ∧ reduce [0, 0] = [] := by decide

theorem interior :
    ReflTransGen Step [0, 1, 2, 2, 1, 3] [0, 1, 1, 3] ∧
    ReflTransGen Step [0, 1, 1, 3] [0, 3] := by
  have h : ReflTransGen Step [0, 1, 2, 2, 1, 3] [0, 1, 1, 3] :=
    .single (.cons _ (.cons _ (.cancel _ _)))
  exact ⟨h, complete h⟩

theorem collapse :
    reduce ((reduce ([0, 3, 2, 5, 0].map (· / 2))).map (· / 2)) = [0, 1, 0] := by
  rw [substitution]
  decide

theorem arbitrary {n m k : Nat} (f : Fin (n + 2) → Fin (m + 2)) (g : Fin (m + 2) → Fin (k + 2))
    (a : List (Fin (n + 2))) :
    reduce ((reduce (a.map f)).map g) = reduce (a.map (g ∘ f)) :=
  substitution f g a

end LeanFormalizations.WalkingPairReductionTests
