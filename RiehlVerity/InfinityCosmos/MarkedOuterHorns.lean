module

public import LeanFormalizations.Quasicategories.LastOuterHornFilling
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import all LeanFormalizations.Quasicategories.PointwiseIsomorphisms

/-!
# Special outer horn filling with the natural marking

[Elements 1.1.14](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=22) including footnote 5 and
[its marked form D.4.6](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=523).
Use the full positive-dimensional marking of Appendix D. Horns carry the
marking induced from the admissible simplex. The target marks every simplex
of dimension at least two, so the only extra check on a filler is on edges.

We use Mathlib's [horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright
2021 Kim Morrison), and [degeneracies](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Degenerate.lean)
by Joël Riou (copyright 2025), and the [homotopy category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright 2024 Mario Carneiro
and Emily Riehl), licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.MarkedOuterHorns

noncomputable section

variable {A B : SSet.{u}}

/-- D.1.1. Only positive degrees are eligible for marking. -/
structure Marking (X : SSet.{u}) where
  thin : ∀ {m : ℕ}, X _⦋m + 1⦌ → Prop
  degenerate : ∀ {m : ℕ} {x : X _⦋m + 1⦌}, x ∈ X.degenerate (m + 1) → thin x

/-- The condition on a map of marked simplicial sets. -/
def Preserves (M : Marking A) (N : Marking B) (p : A ⟶ B) : Prop :=
  ∀ {m : ℕ} (x : A _⦋m + 1⦌), M.thin x → N.thin (p.app _ x)

/-- The regular marking on a simplicial subset. -/
def induced (M : Marking A) (S : A.Subcomplex) : Marking (S : SSet.{u}) where
  thin x := M.thin (S.ι.app _ x)
  degenerate h := M.degenerate (degenerate_app_apply h S.ι)

/-- D.1.7. A nondegenerate face contains all vertices at distance at most one
from k precisely when it is marked. -/
def admissible {n : ℕ} (k : Fin (n + 2)) : Marking (Δ[n + 1] : SSet.{u}) where
  thin {m} x := x ∈ (Δ[n + 1] : SSet.{u}).degenerate (m + 1) ∨
    ∀ i : Fin (n + 2), i.val ≤ k.val + 1 → k.val ≤ i.val + 1 →
      ∃ t : Fin (m + 2), x t = i
  degenerate h := Or.inl h

/-- D.4.5. In degree one use the inverse triangles from 1.1.13,
and in every higher dimension mark everything. -/
def natural (A : SSet.{u}) [A.Quasicategory] : Marking A where
  thin {m} := match m with
    | 0 => fun x ↦ Nonempty (Edge.mk' x).InvStruct
    | _ + 1 => fun _ ↦ True
  degenerate := by
    rintro (_ | m) x hx
    · rw [degenerate_eq_iUnion_range_σ] at hx
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      have e : i = 0 := by omega
      subst i
      exact ⟨(Edge.InvStruct.invStructId y).ofEq rfl⟩
    · trivial


theorem admissible_iff {n m : ℕ} (k : Fin (n + 2)) (x : Δ[n + 1] _⦋m + 1⦌)
    (hx : x ∈ (Δ[n + 1] : SSet.{u}).nonDegenerate (m + 1)) :
    (admissible k).thin x ↔ ∀ i : Fin (n + 2), i.val ≤ k.val + 1 → k.val ≤ i.val + 1 →
      ∃ t : Fin (m + 2), x t = i :=
  or_iff_right hx

variable [A.Quasicategory]

theorem natural_edge (x : A _⦋1⦌) :
    (natural A).thin x ↔ IsIso (HomotopyCategory.homMk (Edge.mk' x)) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨⟨HomotopyCategory.homMk a.inv,
      (HomotopyCategory.homMk_comp_homMk a.homInvId).trans (HomotopyCategory.homMk_id _),
      (HomotopyCategory.homMk_comp_homMk a.invHomId).trans (HomotopyCategory.homMk_id _)⟩⟩
  · intro h
    exact PointwiseIsomorphisms.invStruct_of_isIso_homMk _

theorem natural_higher {m : ℕ} (x : A _⦋m + 2⦌) : (natural A).thin x := True.intro

/-- 1.1.14, footnote 5. The constant edge at the sole horn vertex works on both sides. -/
theorem fill_one (i : Fin 2) (f : (Λ[1,i] : SSet.{u}) ⟶ A) :
    ∃ x : A _⦋0⦌, (horn 1 i).ι ≫ (SSet.const x : Δ[1] ⟶ A) = f ∧
      Preserves (admissible i) (natural A) (SSet.const x) := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have h : j ≠ i := by unfold j; split <;> omega
  let x := f.app _ (horn.face i j h)
  refine ⟨x, ?_, ?_⟩
  · apply horn.hom_ext
    intro k hk
    have : k = j := by omega
    subst k
    simp [x]
  · rintro (_ | m) e _
    · apply (natural A).degenerate
      change A.map (⦋1⦌.const ⦋0⦌ 0).op x ∈ _
      rw [show ⦋1⦌.const ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
      exact A.σ_mem_degenerate 0 x
    · trivial

private theorem misses_third {n : ℕ} (e : Δ[n + 2] _⦋1⦌) (i j k : Fin (n + 3))
    (hi : ∃ t : Fin 2, e t = i) (hj : ∃ t : Fin 2, e t = j)
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    e ∈ (horn (n + 2) i).obj _ := by
  refine (mem_horn_iff_notMem_range e i).2 ⟨k, hki, ?_⟩
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have hab : a ≠ b := by rintro rfl; exact hij (ha.symm.trans hb)
  rintro ⟨c, hc⟩
  rcases (show c = a ∨ c = b by omega) with rfl | rfl
  · exact hki (hc.symm.trans ha)
  · exact hkj (hc.symm.trans hb)

/-- Every extension is marked: a thin edge is degenerate or already in the horn. -/
theorem preserves_extension {n : ℕ} {i : Fin (n + 3)} (hi : i = 0 ∨ i = Fin.last (n + 2))
    (b : Δ[n + 2] ⟶ A)
    (h : Preserves (induced (admissible i) (horn _ i)) (natural A) ((horn _ i).ι ≫ b)) :
    Preserves (admissible i) (natural A) b := by
  rintro (_ | m) e he
  · rcases he with hd | he
    · exact (natural A).degenerate (degenerate_app_apply hd b)
    have hh : e ∈ (horn (n + 2) i).obj _ := by
      have z : (0 : Fin (n + 3)).val = 0 := rfl
      have o : (1 : Fin (n + 3)).val = 1 := rfl
      have l : (Fin.last (n + 2)).val = n + 2 := rfl
      have p : (Fin.last (n + 1)).castSucc.val = n + 1 := rfl
      rcases hi with rfl | rfl
      · exact misses_third e 0 1 (Fin.last _) (he 0 (by omega) (by omega))
          (he 1 (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact misses_third e (Fin.last _) (Fin.last (n + 1)).castSucc 0
          (he _ (by omega) (by omega)) (he _ (by omega) (by omega))
          (by omega) (by omega) (by omega)
    exact h ⟨e, hh⟩ (Or.inr he)
  · trivial

/-- 1.1.14, first horn in dimension at least two. -/
theorem fill_first (n : ℕ) (f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ A)
    (hf : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f))))) :
    ∃ g : Δ[0 + n + 2] ⟶ A, (horn _ 0).ι ≫ g = f :=
  exists_firstOuterHornExtension_of_invStruct n f ((natural_edge _).2 hf)

/-- 1.1.14, last horn in dimension at least two. -/
theorem fill_last (n : ℕ) (f : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ A)
    (hf : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ f))))) :
    ∃ g : Δ[0 + n + 2] ⟶ A, (horn _ (Fin.last (0 + n + 2))).ι ≫ g = f :=
  exists_lastOuterHornExtension_of_invStruct n f ((natural_edge _).2 hf)

private theorem higher (n : ℕ) (k : Fin (0 + n + 3))
    (hk : k = 0 ∨ k = Fin.last (0 + n + 2))
    (f : (Λ[0 + n + 2,k] : SSet.{u}) ⟶ A)
    (h : Preserves (induced (admissible k) (horn _ k)) (natural A) f) :
    ∃ g : Δ[0 + n + 2] ⟶ A, (horn _ k).ι ≫ g = f := by
  rcases hk with rfl | rfl
  · apply fill_first
    apply (natural_edge _).1
    rw [SSet.yonedaEquiv_comp]
    apply h
    change (admissible (0 : Fin (0 + n + 3))).thin
      ((horn _ 0).ι.app _ (SSet.yonedaEquiv (firstOuterHornInitialEdge n)))
    rw [← SSet.yonedaEquiv_comp, firstOuterHornInitialEdge_ι, SSet.yonedaEquiv_map]
    right
    intro i hi _
    have z : (0 : Fin (0 + n + 3)).val = 0 := rfl
    have o : (1 : Fin (0 + n + 3)).val = 1 := rfl
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · apply fill_last
    apply (natural_edge _).1
    rw [SSet.yonedaEquiv_comp]
    apply h
    change (admissible (Fin.last (0 + n + 2))).thin
      ((horn _ _).ι.app _ (SSet.yonedaEquiv (lastOuterHornFinalEdge n)))
    rw [← SSet.yonedaEquiv_comp, lastOuterHornFinalEdge_comp_inclusion, SSet.yonedaEquiv_map]
    right
    intro i _ hi
    have l : (Fin.last (0 + n + 2)).val = 0 + n + 2 := rfl
    have p : (Fin.last (0 + n + 1)).castSucc.val = 0 + n + 1 := rfl
    rcases (show i = (Fin.last (0 + n + 1)).castSucc ∨ i = Fin.last (0 + n + 2)
      by omega) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- D.4.6. Fill a map of marked simplicial sets out of either outer
complicial horn, in every positive dimension. -/
theorem fill {n : ℕ} (k : Fin (n + 2)) (hk : k = 0 ∨ k = Fin.last (n + 1))
    (a : (Λ[n + 1,k] : SSet.{u}) ⟶ A)
    (h : Preserves (induced (admissible k) (horn _ k)) (natural A) a) :
    ∃ b : Δ[n + 1] ⟶ A, (horn _ k).ι ≫ b = a ∧ Preserves (admissible k) (natural A) b := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := fill_one k a
    exact ⟨SSet.const x, hx⟩
  | succ n =>
    let P := fun m : ℕ ↦ ∀ (k : Fin (m + 3)), k = 0 ∨ k = Fin.last (m + 2) →
      ∀ a : (Λ[m + 2,k] : SSet.{u}) ⟶ A,
        Preserves (induced (admissible k) (horn _ k)) (natural A) a →
        ∃ b : Δ[m + 2] ⟶ A, (horn _ k).ι ≫ b = a
    have hn : P n := (congrArg P (Nat.zero_add n)).mp (higher n)
    obtain ⟨b, hb⟩ := hn k hk a h
    exact ⟨b, hb, preserves_extension hk b (hb.symm ▸ h)⟩

end

end LeanFormalizations.Quasicategories.MarkedOuterHorns
