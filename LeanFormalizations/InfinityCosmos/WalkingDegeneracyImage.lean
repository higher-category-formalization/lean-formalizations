module

public import LeanFormalizations.InfinityCosmos.WalkingSquiggleAction

/-!
# Recognizing the degeneracies of the walking adjunction

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Observation 3.1.5 and Definition 3.1.8. Doubling line i omits the level i+1.
No cancellation is possible, and collapsing a doubled line recovers the
unique preimage. Positions are counted from the codomain, starting at zero.
-/

public section

open CategoryTheory SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.WalkingAdjunction.Arrow

open PairReduction

variable {n : ℕ} {s t : Sign}

private theorem cut_sigma (i : Fin (n + 1)) :
    Interval.cut (σ i) = i.castSucc.succ.succAbove :=
  funext fun j ↦ congr_toOrderHom_apply (Interval.ir_σ i) j

private theorem cut_delta (i : Fin (n + 2)) :
    Interval.cut (δ i) = i.predAbove :=
  funext fun j ↦ congr_toOrderHom_apply (Interval.ir_δ i) j

/-- No deletion after doubling a line. Any such deletion would descend to
a deletion in the original strict word by a left inverse. -/
theorem word_sigma (a : Arrow n s t) (i : Fin (n + 1)) :
    (a.act (σ i)).word = a.word.map i.castSucc.succ.succAbove := by
  rw [word_act, cut_sigma]
  apply Normal.reduce_eq
  intro ys h
  have k := h.map i.succ.predAbove
  rw [List.map_map] at k
  have e : i.succ.predAbove ∘ i.castSucc.succ.succAbove = id := by
    exact funext (Fin.predAbove_succAbove i.succ)
  rw [e, List.map_id] at k
  exact a.normal _ k

theorem width_sigma (a : Arrow n s t) (i : Fin (n + 1)) :
    (a.act (σ i)).width = a.width := by
  rw [width_eq, width_eq, word_sigma, List.length_map]

/-- Both signs occur at exactly their old positions, including any interior cuts. -/
theorem sign_sigma (a : Arrow n s t) (i : Fin (n + 1)) (r : Sign) (k : ℕ) :
    (a.act (σ i)).word[k]? = some (level (n + 1) r) ↔
      a.word[k]? = some (level n r) := by
  have e : i.castSucc.succ.succAbove (level n r) = level (n + 1) r := by
    rw [← cut_sigma]
    cases r
    · exact (Interval.endpoints (σ i)).1
    · exact (Interval.endpoints (σ i)).2
  rw [word_sigma, List.getElem?_map, Option.map_eq_some_iff, ← e]
  simp only [Fin.succAbove_right_inj, exists_eq_right]

theorem missing_sigma (a : Arrow n s t) (i : Fin (n + 1)) :
    i.castSucc.succ ∉ (a.act (σ i)).word := by
  rw [word_sigma]
  rintro h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp h
  exact Fin.succAbove_ne _ _ hx

/-- On words missing the specified level, remove one of the doubled lines
and reinsert it. The composite acts as the identity on every letter used. -/
theorem recover_sigma (a : Arrow (n + 1) s t) (i : Fin (n + 1))
    (h : i.castSucc.succ ∉ a.word) : (a.act (δ i.castSucc)).act (σ i) = a := by
  apply word_injective
  rw [word_act, word_act, cut_sigma, cut_delta, reduce_map_reduce, List.map_map]
  have e : a.word.map (i.castSucc.succ.succAbove ∘ i.castSucc.predAbove) = a.word.map id :=
    List.map_congr_left fun x hx ↦
      Fin.succ_succAbove_predAbove (fun eq ↦ h (eq ▸ hx))
  rw [e, List.map_id, a.normal.reduce_eq]

/-- Exact degeneracy image, with the unique preimage supplied by the preceding face. -/
theorem existsUnique_sigma_iff (a : Arrow (n + 1) s t) (i : Fin (n + 1)) :
    (∃! b : Arrow n s t, b.act (σ i) = a) ↔ i.castSucc.succ ∉ a.word := by
  constructor
  · rintro ⟨b, rfl, _⟩
    exact b.missing_sigma i
  · intro h
    refine ⟨a.act (δ i.castSucc), a.recover_sigma i h, ?_⟩
    intro b e
    rw [← e, act_comp, δ_comp_σ_self, act_id]

theorem range_sigma_iff (a : Arrow (n + 1) s t) (i : Fin (n + 1)) :
    a ∈ Set.range (fun b : Arrow n s t ↦ b.act (σ i)) ↔ i.castSucc.succ ∉ a.word := by
  constructor
  · rintro ⟨b, rfl⟩
    exact b.missing_sigma i
  · exact fun h ↦ ⟨_, a.recover_sigma i h⟩

end LeanFormalizations.WalkingAdjunction.Arrow
