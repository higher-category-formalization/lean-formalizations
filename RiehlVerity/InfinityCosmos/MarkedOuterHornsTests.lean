module

import RiehlVerity.InfinityCosmos.MarkedOuterHorns
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
The [nerve instance](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (copyright 2024 Nick Ward),
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`. The interval instance follows
the local regression `LeanFormalizations/Regression/EquivalenceCoreIsofibration.lean`.
-/

open CategoryTheory SSet LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MarkedOuterHorns
open scoped Simplicial

namespace LeanFormalizations.MarkedOuterHornsTests

private theorem interval : (Δ[1] : SSet.{0}).Quasicategory := by
  let e := SSet.stdSimplex.isoNerve.{0} 1
  constructor
  intro d j f h0 hd
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hd (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

private theorem arrow :
    let _ := interval
    ¬ Preserves (admissible (0 : Fin 2)) (natural (Δ[1] : SSet.{0})) (𝟙 _) := by
  let _ := interval
  dsimp only
  intro h
  let x : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  obtain ⟨a⟩ := h x (Or.inr fun i _ _ ↦ ⟨i, rfl⟩)
  have h₀ : a.inv.edge 0 = 1 := congrArg (fun v : Δ[1] _⦋0⦌ ↦ v 0) a.inv.src_eq
  have h₁ : a.inv.edge 1 = 0 := congrArg (fun v : Δ[1] _⦋0⦌ ↦ v 0) a.inv.tgt_eq
  have := (stdSimplex.objEquiv a.inv.edge).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  change a.inv.edge 0 ≤ a.inv.edge 1 at this
  rw [h₀, h₁] at this
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) this

private theorem missing :
    ¬ (admissible (0 : Fin 3)).thin
      (stdSimplex.objEquiv.{0}.symm (SimplexCategory.mkOfLe 0 2 (by decide))) := by
  rw [admissible_iff _ _ ((stdSimplex.mem_nonDegenerate_iff_strictMono _).2 ?_)]
  · intro h
    obtain ⟨i, hi⟩ := h 1 (by decide) (by decide)
    fin_cases i <;> revert hi <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem endpoints (i : Fin 2) (f : (Λ[1,i] : SSet.{0}) ⟶ Δ[1]) :
    ∃ x : (Δ[1] : SSet.{0}) _⦋0⦌, (horn 1 i).ι ≫ SSet.const x = f := by
  let _ := interval
  obtain ⟨x, h, _⟩ := fill_one i f
  exact ⟨x, h⟩

private theorem triangle (k : Fin 3) (hk : k ≠ 1) (f : (Λ[2,k] : SSet.{0}) ⟶ Δ[1])
    (h : let _ := interval
         Preserves (induced (admissible k) (horn 2 k)) (natural _) f) :
    ∃ g : Δ[2] ⟶ Δ[1], (horn 2 k).ι ≫ g = f ∧
      (let _ := interval
       Preserves (admissible k) (natural (Δ[1] : SSet.{0})) g) := by
  let _ := interval
  exact fill k (by fin_cases k <;> simp_all) f h

end LeanFormalizations.MarkedOuterHornsTests
