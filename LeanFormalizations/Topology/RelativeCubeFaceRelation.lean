/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.RelativeCubeBoundaryPair

import Mathlib.Tactic.Module

/-!
# The geometric sweep of relative cubical faces

Sweeping adjacent coordinates collapses their common end faces into the
codimension-two faces of the original cube. The opposite ends in the remaining
coordinates still have boundary in the subspace. This is the geometric step
of the [Tau Ceti face relation](https://github.com/TauCetiProject/TauCeti/blob/f5dcd9f0769ee52f239c814bed2c5e5ada20dfb5/TauCeti/AlgebraicTopology/Homotopy/Relative/Pair/FaceRelation.lean).
-/

public section

noncomputable section

open Set
open scoped unitInterval Topology BigOperators

namespace Cube

/-- The boundary of the square in product coordinates. -/
def squareBoundary : Set (I × I) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

private theorem mem_squareBoundary_iff {z : I × I} :
    z ∈ squareBoundary ↔ z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1 :=
  Iff.rfl

section OnSquare

variable {N : Type*} [DecidableEq N] {i j k : N}

/-- The self-map of the cube `I^N` that applies a self-map `S` of the square to the coordinates `i`
and `j`, and leaves the other coordinates unchanged. -/
def cubeOnSquare (i j : N) (S : C(I × I, I × I)) : C(I^N, I^N) where
  toFun z := Function.update (Function.update z i (S (z i, z j)).1) j (S (z i, z j)).2

theorem cubeOnSquare_apply (i j : N) (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z =
      Function.update (Function.update z i (S (z i, z j)).1) j (S (z i, z j)).2 :=
  (rfl)

@[simp]
theorem cubeOnSquare_apply_left (hij : i ≠ j) (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z i = (S (z i, z j)).1 := by
  simp [cubeOnSquare_apply, hij]

@[simp]
theorem cubeOnSquare_apply_right (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z j = (S (z i, z j)).2 := by
  simp [cubeOnSquare_apply]

@[simp]
theorem cubeOnSquare_apply_of_ne (hi : k ≠ i) (hj : k ≠ j) (S : C(I × I, I × I)) (z : I^N) :
    cubeOnSquare i j S z k = z k := by
  simp [cubeOnSquare_apply, hi, hj]

/-- If `S` preserves the boundary of the square, then applying it to two coordinates preserves the
boundary of the cube. -/
theorem mapsTo_cubeOnSquare (hij : i ≠ j) {S : C(I × I, I × I)}
    (hS : MapsTo S squareBoundary squareBoundary) :
    MapsTo (cubeOnSquare i j S) (Cube.boundary N) (Cube.boundary N) := by
  rintro z ⟨k, hk⟩
  by_cases h : k = i ∨ k = j
  · have := hS (x := (z i, z j)) (by
      rcases h with rfl | rfl <;> simp only [mem_squareBoundary_iff] <;> tauto)
    rw [mem_squareBoundary_iff, ← or_assoc] at this
    rw [← cubeOnSquare_apply_left hij, ← cubeOnSquare_apply_right] at this
    exact this.elim (fun h ↦ ⟨i, h⟩) fun h ↦ ⟨j, h⟩
  · rw [not_or] at h
    exact ⟨k, by rwa [cubeOnSquare_apply_of_ne h.1 h.2]⟩

end OnSquare

/-- The point of parameter `s` on the segment joining two points of the boundary of the square:
the one at arc length `p.1` from `(0, 0)` along the sides `t = 0` and `s = 1`, and the one at arc
length `p.2` from `(0, 0)` along the sides `s = 0` and `t = 1`. Arc lengths are clamped to
`[0, 2]`. -/
private def boundarySegment (p : ℝ × ℝ) (s : I) : I × I :=
  (Icc.convexComb (projIcc 0 1 zero_le_one p.1) (projIcc 0 1 zero_le_one (p.2 - 1)) s,
    Icc.convexComb (projIcc 0 1 zero_le_one (p.1 - 1)) (projIcc 0 1 zero_le_one p.2) s)

private lemma continuous_boundarySegment :
    Continuous fun q : (ℝ × ℝ) × I ↦ boundarySegment q.1 q.2 := by
  unfold boundarySegment
  exact (Icc.continuous_convexComb_prod.comp (f := fun q : (ℝ × ℝ) × I ↦
    (projIcc (0 : ℝ) 1 zero_le_one q.1.1, projIcc (0 : ℝ) 1 zero_le_one (q.1.2 - 1), q.2))
      (by fun_prop)).prodMk
    (Icc.continuous_convexComb_prod.comp (f := fun q : (ℝ × ℝ) × I ↦
      (projIcc (0 : ℝ) 1 zero_le_one (q.1.1 - 1), projIcc (0 : ℝ) 1 zero_le_one q.1.2, q.2))
        (by fun_prop))

/-- The ends of the segments lie on the boundary of the square. -/
private lemma boundarySegment_mem_of_ends (p : ℝ × ℝ) {s : I} (hs : s = 0 ∨ s = 1) :
    boundarySegment p s ∈ squareBoundary := by
  have h (r : ℝ) :
      projIcc (0 : ℝ) 1 zero_le_one r = 1 ∨ projIcc (0 : ℝ) 1 zero_le_one (r - 1) = 0 :=
    (le_total 1 r).imp (projIcc_of_right_le _) fun hr ↦ projIcc_of_le_left _ (by linarith)
  rw [mem_squareBoundary_iff]
  rcases hs with rfl | rfl <;> simp only [boundarySegment, Icc.convexComb_zero, Icc.convexComb_one]
  · have := h p.1
    tauto
  · have := h p.2
    tauto

/-- The segments joining two points of one side of the square lie on that side. The four cases are
the sides `s = 0`, `t = 0`, `t = 1` and `s = 1`. -/
private lemma boundarySegment_mem_of_side {p : ℝ × ℝ}
    (hp : p.1 = 0 ∧ p.2 ≤ 1 ∨ p.1 ≤ 1 ∧ p.2 = 0 ∨ p.1 = 2 ∧ 1 ≤ p.2 ∨ 1 ≤ p.1 ∧ p.2 = 2) (s : I) :
    boundarySegment p s ∈ squareBoundary := by
  have h₀ {r : ℝ} (hr : r ≤ 0) : projIcc (0 : ℝ) 1 zero_le_one r = 0 := projIcc_of_le_left _ hr
  have h₁ {r : ℝ} (hr : 1 ≤ r) : projIcc (0 : ℝ) 1 zero_le_one r = 1 := projIcc_of_right_le _ hr
  rw [mem_squareBoundary_iff]
  rcases hp with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact .inl (by simp only [boundarySegment]; rw [h₀ h.le, h₀ (by linarith), Icc.convexComb_eq])
  · exact .inr (.inr (.inl (by
      simp only [boundarySegment]; rw [h₀ h'.le, h₀ (by linarith), Icc.convexComb_eq])))
  · exact .inr (.inr (.inr (by
      simp only [boundarySegment]; rw [h₁ h', h₁ (by linarith), Icc.convexComb_eq])))
  · exact .inr (.inl (by
      simp only [boundarySegment]; rw [h₁ h, h₁ (by linarith), Icc.convexComb_eq]))

/-- **The sweep of the square**: for each `t`, the segment `s ↦ squareSweep (s, t)` joins the
points at time `t` of the two paths along the boundary of the square from `(0, 0)` to `(1, 1)`, the
first along the sides `t = 0` and `s = 1`, the second along the sides `s = 0` and `t = 1`. -/
def squareSweep : C(I × I, I × I) where
  toFun x := boundarySegment (2 * x.2, 2 * x.2) x.1
  continuous_toFun := continuous_boundarySegment.comp
    (f := fun x : I × I ↦ ((2 * (x.2 : ℝ), 2 * (x.2 : ℝ)), x.1)) (by fun_prop)

private lemma squareSweep_eq_boundarySegment (s t : I) :
    squareSweep (s, t) = boundarySegment (2 * t, 2 * t) s :=
  rfl

/-- The value of the sweep at `(s, t)` is the point of parameter `s` on the segment from the point
at time `t` of the path along the sides `t = 0` and `s = 1` to the point at time `t` of the path
along the sides `s = 0` and `t = 1`. -/
theorem squareSweep_apply (s t : I) :
    squareSweep (s, t) =
      (Icc.convexComb (projIcc 0 1 zero_le_one (2 * (t : ℝ)))
          (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) s,
        Icc.convexComb (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))
          (projIcc 0 1 zero_le_one (2 * (t : ℝ))) s) :=
  (rfl)

/-- The sweep collapses the side `t = 0` to the corner `(0, 0)`. -/
@[simp]
theorem squareSweep_apply_zero_right (s : I) : squareSweep (s, 0) = (0, 0) := by
  simp [squareSweep_apply, projIcc_of_le_left]

/-- The sweep collapses the side `t = 1` to the corner `(1, 1)`. -/
@[simp]
theorem squareSweep_apply_one_right (s : I) : squareSweep (s, 1) = (1, 1) := by
  norm_num [squareSweep_apply, projIcc_of_right_le]

/-- On the first half of the side `s = 0`, the sweep runs along the side `t = 0`. -/
theorem squareSweep_apply_zero_left_of_half {t y : I} (h : (t : ℝ) = y / 2) :
    squareSweep (0, t) = (y, 0) := by
  have ht : 2 * (t : ℝ) = y := by linarith
  simp [squareSweep_apply, ht, projIcc_of_le_left, unitInterval.le_one]

/-- On the second half of the side `s = 0`, the sweep runs along the side `s = 1`. -/
theorem squareSweep_apply_zero_left_of_half_add {t y : I} (h : (t : ℝ) = (y + 1) / 2) :
    squareSweep (0, t) = (1, y) := by
  have ht : 2 * (t : ℝ) = y + 1 := by linarith
  simp [squareSweep_apply, ht, projIcc_of_right_le, unitInterval.nonneg]

/-- On the first half of the side `s = 1`, the sweep runs along the side `s = 0`. -/
theorem squareSweep_apply_one_left_of_half {t y : I} (h : (t : ℝ) = y / 2) :
    squareSweep (1, t) = (0, y) := by
  have ht : 2 * (t : ℝ) = y := by linarith
  simp [squareSweep_apply, ht, projIcc_of_le_left, unitInterval.le_one]

/-- On the second half of the side `s = 1`, the sweep runs along the side `t = 1`. -/
theorem squareSweep_apply_one_left_of_half_add {t y : I} (h : (t : ℝ) = (y + 1) / 2) :
    squareSweep (1, t) = (y, 1) := by
  have ht : 2 * (t : ℝ) = y + 1 := by linarith
  simp [squareSweep_apply, ht, projIcc_of_right_le, unitInterval.nonneg]

/-- The homotopy moving the ends of the segments of the sweep linearly in arc length: if the
segments at `t = 0` and at `t = 1` stay on sides of the square, it is a homotopy through self-maps
of the pair `(I², ∂I²)`. -/
private theorem squareSweep_homotopicWith_of_segments {S : C(I × I, I × I)} (p : I → ℝ × ℝ)
    (hp : Continuous p) (hS : ∀ s t, S (s, t) = boundarySegment (p t) s)
    (h₀ : p 0 = (0, 1) ∨ p 0 = (1, 0)) (h₁ : p 1 = (1, 2) ∨ p 1 = (2, 1)) :
    squareSweep.HomotopicWith S fun f ↦ MapsTo f squareBoundary squareBoundary := by
  refine ⟨{ toFun := fun q ↦ boundarySegment
              ((1 - (q.1 : ℝ)) • (2 * (q.2.2 : ℝ), 2 * (q.2.2 : ℝ)) + (q.1 : ℝ) • p q.2.2) q.2.1
            continuous_toFun := continuous_boundarySegment.comp (f := fun q : I × (I × I) ↦
              ((1 - (q.1 : ℝ)) • (2 * (q.2.2 : ℝ), 2 * (q.2.2 : ℝ)) + (q.1 : ℝ) • p q.2.2,
                q.2.1)) (by fun_prop)
            map_zero_left := fun x ↦ by simp [← squareSweep_eq_boundarySegment]
            map_one_left := fun x ↦ by simp [← hS]
            prop' := fun u x hx ↦ ?_ }⟩
  have hu := u.property.2
  rw [mem_squareBoundary_iff, ← or_assoc] at hx
  rcases hx with hs | ht | ht
  · exact boundarySegment_mem_of_ends _ hs
  · refine boundarySegment_mem_of_side ?_ _
    rcases h₀ with h | h <;> simp [ht, h, hu]
  · refine boundarySegment_mem_of_side ?_ _
    simp only [ht, Icc.coe_one, mul_one]
    rcases h₁ with h | h <;> simp only [h, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    · exact .inr (.inr (.inr ⟨by linarith, by ring⟩))
    · exact .inr (.inr (.inl ⟨by ring, by linarith⟩))

/-- **The sweep is homotopic to the transposition** `(s, t) ↦ (t, s)` through self-maps of the pair
`(I², ∂I²)`. -/
theorem squareSweep_homotopicWith_prodSwap :
    squareSweep.HomotopicWith .prodSwap fun f ↦ MapsTo f squareBoundary squareBoundary :=
  squareSweep_homotopicWith_of_segments (fun t ↦ (t, 1 + t)) (by fun_prop)
    (fun s t ↦ by simp [boundarySegment, projIcc_of_le_left, projIcc_of_right_le,
      unitInterval.le_one, unitInterval.nonneg])
    (.inl (by simp)) (.inl (by norm_num))

/-- The sweep preserves the boundary of the square. -/
theorem mapsTo_squareSweep : MapsTo squareSweep squareBoundary squareBoundary := by
  obtain ⟨F⟩ := squareSweep_homotopicWith_prodSwap
  simpa using F.prop 0

/-- **The sweep is homotopic to the reflection** `(s, t) ↦ (1 - s, t)` through self-maps of the pair
`(I², ∂I²)`. -/
theorem squareSweep_homotopicWith_prodMap_symm :
    squareSweep.HomotopicWith (.prodMap ⟨σ, unitInterval.continuous_symm⟩ (.id I))
      fun f ↦ MapsTo f squareBoundary squareBoundary :=
  squareSweep_homotopicWith_of_segments (fun t ↦ (1 + t, t)) (by fun_prop)
    (fun s t ↦ by
      have h : Icc.convexComb 1 0 s = σ s := by ext; simp
      simp [boundarySegment, projIcc_of_le_left, projIcc_of_right_le,
        unitInterval.le_one, unitInterval.nonneg, h])
    (.inr (by simp)) (.inr (by norm_num))

section Faces

variable {Y : Type*} [TopologicalSpace Y] {B : Set Y} {m : ℕ}

/-- Restrict a cube to the specified coordinate face. -/
@[expose] def faceAt (j : Fin (m + 1)) (t : I) (c : C(I^Fin (m + 1), Y)) : C(I^Fin m, Y) where
  toFun z := c (j.insertNth t z)
  continuous_toFun := c.continuous.comp (continuous_const.finInsertNth j continuous_id)

@[simp]
theorem faceAt_apply (j : Fin (m + 1)) (t : I) (c : C(I^Fin (m + 1), Y))
    (z : I^Fin m) : faceAt j t c z = c (j.insertNth t z) :=
  rfl

variable {c : C(I^Fin (m + 1), Y)}

/-- The cube `c` sends every point with two coordinates at an end of the interval to `B`; that is,
its faces have boundary in `B`. -/
def EdgesMapTo (B : Set Y) {m : ℕ} (c : C(I^Fin m, Y)) : Prop :=
  ∀ ⦃z : I^Fin m⦄ ⦃i j : Fin m⦄, i ≠ j → (z i = 0 ∨ z i = 1) → (z j = 0 ∨ z j = 1) → c z ∈ B

theorem edgesMapTo_iff {m : ℕ} {c : C(I^Fin (m + 1), Y)} :
    EdgesMapTo B c ↔
      ∀ (j : Fin (m + 1)) (t : I), (t = 0 ∨ t = 1) →
        MapsTo (faceAt j t c) (Cube.boundary (Fin m)) B := by
  constructor
  · rintro h j t ht y ⟨l, hl⟩
    rw [faceAt_apply]
    exact h (Fin.succAbove_ne j l).symm (by simpa using ht) (by simpa using hl)
  · rintro h z i j hij hi hj
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    have := h i (z i) hi (x := i.removeNth z) ⟨l, by simpa [Fin.removeNth_apply] using hj⟩
    rwa [faceAt_apply, Fin.insertNth_self_removeNth] at this

/-- The self-map of the cube sweeping the coordinates `l` and `l + 1`. -/
@[expose] def sweepAdjacent (l : Fin m) : C(I^Fin (m + 1), I^Fin (m + 1)) :=
  cubeOnSquare l.castSucc l.succ squareSweep

/-- The sweep collapses the faces `z (l + 1) = 0` and `z (l + 1) = 1` to edges. -/
theorem EdgesMapTo.comp_sweepAdjacent_mem (hc : EdgesMapTo B c) {l : Fin m} {z : I^Fin (m + 1)}
    (hz : z l.succ = 0 ∨ z l.succ = 1) : c (sweepAdjacent l z) ∈ B := by
  refine hc l.castSucc_lt_succ.ne ?_ ?_ <;> rcases hz with hz | hz <;>
    simp [sweepAdjacent, cubeOnSquare_apply_left l.castSucc_lt_succ.ne, hz]

theorem sweepAdjacent_apply_of_ne {l : Fin m} {i : Fin (m + 1)} (h : i ≠ l.castSucc)
    (h' : i ≠ l.succ) (z : I^Fin (m + 1)) : sweepAdjacent l z i = z i :=
  cubeOnSquare_apply_of_ne h h' _ z

/-- Sweeping two coordinates of a cube whose faces have boundary in `B` gives another one. -/
theorem EdgesMapTo.comp_sweepAdjacent (hc : EdgesMapTo B c) (l : Fin m) :
    EdgesMapTo B (c.comp (sweepAdjacent l)) := by
  intro z i j hij hi hj
  rw [ContinuousMap.comp_apply]
  by_cases hl : z l.succ = 0 ∨ z l.succ = 1
  · exact hc.comp_sweepAdjacent_mem hl
  -- One of the two coordinates is not swept.
  wlog hi' : i ≠ l.castSucc generalizing i j
  · exact this hij.symm hj hi (by rintro rfl; exact hij (not_not.1 hi'))
  have hil : i ≠ l.succ := by rintro rfl; exact hl hi
  have hjl : j ≠ l.succ := by rintro rfl; exact hl hj
  have hi₂ : sweepAdjacent l z i = 0 ∨ sweepAdjacent l z i = 1 := by rwa [sweepAdjacent_apply_of_ne hi' hil]
  rcases eq_or_ne j l.castSucc with rfl | hj'
  · have h := mapsTo_squareSweep (x := (z l.castSucc, z l.succ)) (by
      rw [mem_squareBoundary_iff]; tauto)
    rw [mem_squareBoundary_iff, ← or_assoc] at h
    rcases h with h | h
    · exact hc hij hi₂ (by rwa [sweepAdjacent, cubeOnSquare_apply_left l.castSucc_lt_succ.ne])
    · exact hc hil hi₂ (by rwa [sweepAdjacent, cubeOnSquare_apply_right])
  · exact hc hij hi₂ (by rwa [sweepAdjacent_apply_of_ne hj' hjl])

/-- The inclusion of the first half of a cube in coordinate `j`. -/
@[expose] def cubeLeftHalf (j : Fin m) : C(I^Fin m, I^Fin m) where
  toFun z := Function.update z j (projIcc 0 1 zero_le_one ((z j : ℝ) / 2))
  continuous_toFun := by fun_prop

/-- The inclusion of the second half of a cube in coordinate `j`. -/
@[expose] def cubeRightHalf (j : Fin m) : C(I^Fin m, I^Fin m) where
  toFun z := Function.update z j (projIcc 0 1 zero_le_one (((z j : ℝ) + 1) / 2))
  continuous_toFun := by fun_prop

private theorem coe_cubeLeftHalf_apply_self (j : Fin m) (z : I^Fin m) :
    ((cubeLeftHalf j z j : I) : ℝ) = (z j : ℝ) / 2 := by
  change ((Function.update z j (projIcc 0 1 zero_le_one ((z j : ℝ) / 2)) j : I) : ℝ) = _
  rw [Function.update_self, projIcc_of_mem _ ⟨by linarith [(z j).2.1], by linarith [(z j).2.2]⟩]

private theorem coe_cubeRightHalf_apply_self (j : Fin m) (z : I^Fin m) :
    ((cubeRightHalf j z j : I) : ℝ) = ((z j : ℝ) + 1) / 2 := by
  change ((Function.update z j (projIcc 0 1 zero_le_one (((z j : ℝ) + 1) / 2)) j : I) : ℝ) = _
  rw [Function.update_self, projIcc_of_mem _ ⟨by linarith [(z j).2.1], by linarith [(z j).2.2]⟩]

private theorem update_cubeLeftHalf_self (j : Fin m) (z : I^Fin m) :
    Function.update (cubeLeftHalf j z) j (z j) = z := by
  change Function.update (Function.update z j _) j (z j) = z
  simp

private theorem update_cubeRightHalf_self (j : Fin m) (z : I^Fin m) :
    Function.update (cubeRightHalf j z) j (z j) = z := by
  change Function.update (Function.update z j _) j (z j) = z
  simp

private theorem insertNth_castSucc_apply_succ (j : Fin m) (t : I) (z : I^Fin m) :
    (j.castSucc.insertNth t z : I^Fin (m + 1)) j.succ = z j := by
  rw [← Fin.succAbove_castSucc_self j, Fin.insertNth_apply_succAbove]

private theorem update_insertNth_castSucc {α : Sort*} (k : Fin m) (y : Fin m → α) (u v : α) :
    Function.update (k.castSucc.insertNth u y : Fin (m + 1) → α) k.succ v =
      Function.update (k.succ.insertNth v y : Fin (m + 1) → α) k.castSucc u := by
  have hk : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  ext l
  rcases lt_trichotomy l k.castSucc with h | rfl | h
  · rw [Function.update_of_ne (h.trans Fin.castSucc_lt_succ).ne, Function.update_of_ne h.ne,
      Fin.insertNth_apply_below h, Fin.insertNth_apply_below (h.trans Fin.castSucc_lt_succ)]
    simp
  · simp [hk]
  rcases eq_or_lt_of_le (Fin.castSucc_lt_iff_succ_le.1 h) with h' | h'
  · subst h'; simp [hk.symm]
  · rw [Function.update_of_ne h'.ne', Function.update_of_ne h.ne', Fin.insertNth_apply_above h,
      Fin.insertNth_apply_above h']
    simp

/-- The faces of a swept cube in a coordinate that is not swept are swept faces. -/
private lemma faceAt_comp_sweepAdjacent_of_ne {l : Fin m} {j : Fin (m + 1)} {i i' : Fin m}
    (hi : j.succAbove i = l.castSucc) (hi' : j.succAbove i' = l.succ) (t : I) :
    faceAt j t (c.comp (sweepAdjacent l)) = (faceAt j t c).comp (cubeOnSquare i i' squareSweep) := by
  ext y
  simp only [faceAt_apply, ContinuousMap.comp_apply, sweepAdjacent, cubeOnSquare_apply, ← hi, ← hi',
    Fin.insertNth_apply_succAbove, Fin.insertNth_update]

/-- Where the sweep runs along the face `z (l + 1) = d`, it is the inclusion of that face. -/
private lemma sweepAdjacent_insertNth_eq_succ {l : Fin m} {e d : I} {y y' : I^Fin m}
    (h : squareSweep (e, y' l) = (y l, d)) (hy : Function.update y' l (y l) = y) :
    sweepAdjacent l (l.castSucc.insertNth e y') = l.succ.insertNth d y := by
  rw [sweepAdjacent, cubeOnSquare_apply, Fin.insertNth_apply_same, insertNth_castSucc_apply_succ, h,
    Fin.update_insertNth, update_insertNth_castSucc]
  conv_rhs => rw [← hy, Fin.insertNth_update, Fin.succAbove_succ_self]

/-- Where the sweep runs along the face `z l = d`, it is the inclusion of that face. -/
private lemma sweepAdjacent_insertNth_eq_castSucc {l : Fin m} {e d : I} {y y' : I^Fin m}
    (h : squareSweep (e, y' l) = (d, y l)) (hy : Function.update y' l (y l) = y) :
    sweepAdjacent l (l.castSucc.insertNth e y') = l.castSucc.insertNth d y := by
  rw [sweepAdjacent, cubeOnSquare_apply, Fin.insertNth_apply_same, insertNth_castSucc_apply_succ, h,
    Fin.update_insertNth]
  conv_rhs => rw [← hy, Fin.insertNth_update, Fin.succAbove_castSucc_self]

/-! The four halves of the two faces of a swept cube in the coordinate `l`. -/

private lemma face_zero_comp_sweepAdjacent_leftHalf (l : Fin m) :
    (faceAt l.castSucc 0 (c.comp (sweepAdjacent l))).comp (cubeLeftHalf l) = faceAt l.succ 0 c := by
  ext y
  simp only [ContinuousMap.comp_apply, faceAt_apply]
  rw [sweepAdjacent_insertNth_eq_succ
    (squareSweep_apply_zero_left_of_half (coe_cubeLeftHalf_apply_self l y))
    (update_cubeLeftHalf_self l y)]

private lemma face_zero_comp_sweepAdjacent_rightHalf (l : Fin m) :
    (faceAt l.castSucc 0 (c.comp (sweepAdjacent l))).comp (cubeRightHalf l) = faceAt l.castSucc 1 c := by
  ext y
  simp only [ContinuousMap.comp_apply, faceAt_apply]
  rw [sweepAdjacent_insertNth_eq_castSucc
    (squareSweep_apply_zero_left_of_half_add (coe_cubeRightHalf_apply_self l y))
    (update_cubeRightHalf_self l y)]

private lemma face_one_comp_sweepAdjacent_leftHalf (l : Fin m) :
    (faceAt l.castSucc 1 (c.comp (sweepAdjacent l))).comp (cubeLeftHalf l) = faceAt l.castSucc 0 c := by
  ext y
  simp only [ContinuousMap.comp_apply, faceAt_apply]
  rw [sweepAdjacent_insertNth_eq_castSucc
    (squareSweep_apply_one_left_of_half (coe_cubeLeftHalf_apply_self l y))
    (update_cubeLeftHalf_self l y)]

private lemma face_one_comp_sweepAdjacent_rightHalf (l : Fin m) :
    (faceAt l.castSucc 1 (c.comp (sweepAdjacent l))).comp (cubeRightHalf l) = faceAt l.succ 1 c := by
  ext y
  simp only [ContinuousMap.comp_apply, faceAt_apply]
  rw [sweepAdjacent_insertNth_eq_succ
    (squareSweep_apply_one_left_of_half_add (coe_cubeRightHalf_apply_self l y))
    (update_cubeRightHalf_self l y)]

/-- The two faces of a swept cube in the coordinate `l` send the wall halfway along the coordinate
`l + 1`, where the sweep passes a corner of the square, to `B`. -/
private lemma EdgesMapTo.faceAt_comp_sweepAdjacent_mem (hc : EdgesMapTo B c) {l : Fin m} {t : I}
    (ht : t = 0 ∨ t = 1) {y : I^Fin m} (hy : (y l : ℝ) = 1 / 2) :
    faceAt l.castSucc t (c.comp (sweepAdjacent l)) y ∈ B := by
  have hy' : (y l : ℝ) = (1 : I) / 2 := by simpa using hy
  have hl : (l.castSucc.insertNth t y : I^Fin (m + 1)) l.succ = y l :=
    insertNth_castSucc_apply_succ l t y
  rw [faceAt_apply, ContinuousMap.comp_apply]
  rcases ht with rfl | rfl <;> refine hc l.castSucc_lt_succ.ne ?_ ?_ <;>
    simp [sweepAdjacent, cubeOnSquare_apply_left l.castSucc_lt_succ.ne, hl,
      squareSweep_apply_zero_left_of_half hy', squareSweep_apply_one_left_of_half hy']

/-- If every face other than the two faces in the first coordinate lies in the subspace,
the cube is a homotopy through boundary-preserving maps between those two faces. -/
theorem faceAt_zero_homotopicWith_one (c : C(I^Fin (m + 1), Y))
    (hc : ∀ z (j : Fin (m + 1)), j ≠ 0 → (z j = 0 ∨ z j = 1) → c z ∈ B) :
    (faceAt 0 0 c).HomotopicWith (faceAt 0 1 c) fun f ↦ MapsTo f (Cube.boundary (Fin m)) B := by
  refine ⟨{
    toFun := fun p ↦ c (Fin.cons p.1 p.2)
    continuous_toFun := c.continuous.comp (Continuous.finCons (A := fun _ ↦ I) continuous_fst continuous_snd)
    map_zero_left := fun y ↦ by simp [Fin.insertNth_zero']
    map_one_left := fun y ↦ by simp [Fin.insertNth_zero']
    prop' := fun t y ⟨l, hl⟩ ↦ hc _ l.succ (Fin.succ_ne_zero l) (by simpa using hl) }⟩

private def signedFaceTerm {G : Type*} [AddCommGroup G]
    (value : C(I^Fin m, Y) → G) (c : C(I^Fin (m + 1), Y)) (j : Fin (m + 1)) : G :=
  (-1 : ℤ) ^ (j : ℕ) • (value (faceAt j 0 c) - value (faceAt j 1 c))

private theorem signedFaceTerm_eq_zero {G : Type*} [AddCommGroup G]
    (value : C(I^Fin m, Y) → G) (hSubspace : ∀ g : C(I^Fin m, Y), Set.range g ⊆ B → value g = 0)
    {j : Fin (m + 1)} (h : ∀ z, (z j = 0 ∨ z j = 1) → c z ∈ B) :
    signedFaceTerm value c j = 0 := by
  have hz (t : I) (ht : t = 0 ∨ t = 1) : value (faceAt j t c) = 0 :=
    hSubspace _ (range_subset_iff.2 fun y ↦ by
      rw [faceAt_apply]
      exact h _ (by simpa using ht))
  rw [signedFaceTerm, hz 0 (.inl rfl), hz 1 (.inr rfl), sub_self, smul_zero]

/-- The signed cubical boundary has zero value whenever the cube's codimension-two faces
lie in the subspace. The value operation must respect pair homotopies and subdivision,
vanish on cubes in the subspace, and change sign under the two-coordinate sweep.

The proof sweeps adjacent coordinate pairs in reverse order. At each stage the sweep
reverses the signed sum and collapses the two faces in one more coordinate. The final two
faces are the endpoints of a homotopy through maps of pairs. -/
theorem sum_signed_face_values_eq_zero {G : Type*} [AddCommGroup G]
    (value : C(I^Fin m, Y) → G)
    (hSubspace : ∀ g : C(I^Fin m, Y), Set.range g ⊆ B → value g = 0)
    (hHomotopy : ∀ g h, (g.HomotopicWith h fun f ↦ MapsTo f (Cube.boundary (Fin m)) B) →
      value g = value h)
    (hSweep : ∀ g : C(I^Fin m, Y), MapsTo g (Cube.boundary (Fin m)) B → ∀ i j, i ≠ j →
      value (g.comp (cubeOnSquare i j squareSweep)) = -value g)
    (hSplit : ∀ g : C(I^Fin m, Y), MapsTo g (Cube.boundary (Fin m)) B →
      ∀ j : Fin m, (∀ z, (z j : ℝ) = 1 / 2 → g z ∈ B) →
        value g = value (g.comp (cubeLeftHalf j)) + value (g.comp (cubeRightHalf j)))
    (hc : EdgesMapTo B c) :
    ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) •
      (value (faceAt j 0 c) - value (faceAt j 1 c)) = 0 := by
  change ∑ j : Fin (m + 1), signedFaceTerm value c j = 0
  have hsweep (c : C(I^Fin (m + 1), Y)) (hc : EdgesMapTo B c) (l : Fin m) :
      ∑ j, signedFaceTerm value (c.comp (sweepAdjacent l)) j =
        -∑ j, signedFaceTerm value c j := by
    have hf := edgesMapTo_iff.1 (hc.comp_sweepAdjacent l)
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib,
      Fintype.sum_eq_add l.castSucc l.succ l.castSucc_lt_succ.ne]
    · rw [signedFaceTerm_eq_zero value hSubspace (j := l.succ) fun z hz ↦ hc.comp_sweepAdjacent_mem hz]
      simp only [signedFaceTerm]
      rw [hSplit _ (hf l.castSucc 0 (.inl rfl)) l fun y hy ↦
          hc.faceAt_comp_sweepAdjacent_mem (.inl rfl) hy,
        hSplit _ (hf l.castSucc 1 (.inr rfl)) l fun y hy ↦
          hc.faceAt_comp_sweepAdjacent_mem (.inr rfl) hy,
        face_zero_comp_sweepAdjacent_leftHalf, face_zero_comp_sweepAdjacent_rightHalf,
        face_one_comp_sweepAdjacent_leftHalf, face_one_comp_sweepAdjacent_rightHalf]
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
      module
    · rintro j ⟨hj, hj'⟩
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hj.symm
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hj'.symm
      have hii' : i ≠ i' := by
        rintro rfl
        exact l.castSucc_lt_succ.ne (hi.symm.trans hi')
      simp only [signedFaceTerm, faceAt_comp_sweepAdjacent_of_ne hi hi',
        hSweep _ (edgesMapTo_iff.1 hc j 0 (.inl rfl)) i i' hii',
        hSweep _ (edgesMapTo_iff.1 hc j 1 (.inr rfl)) i i' hii']
      module
  suffices ∀ (k : ℕ) (c : C(I^Fin (m + 1), Y)), EdgesMapTo B c →
      (∀ z (j : Fin (m + 1)), k < (j : ℕ) → (z j = 0 ∨ z j = 1) → c z ∈ B) →
      ∑ j, signedFaceTerm value c j = 0 from this m c hc fun z j hj ↦ absurd j.isLt (by omega)
  intro k
  induction k with
  | zero =>
    intro c _ h
    have h' z (j : Fin (m + 1)) (hj : j ≠ 0) := h z j (Nat.pos_of_ne_zero (Fin.val_ne_iff.2 hj))
    have he := hHomotopy _ _ (faceAt_zero_homotopicWith_one c h')
    rw [Fintype.sum_eq_single (0 : Fin (m + 1)) fun j hj ↦ signedFaceTerm_eq_zero value hSubspace fun z ↦ h' z j hj,
      signedFaceTerm, he, sub_self, smul_zero]
  | succ k ih =>
    intro c hc h
    by_cases hk : k < m
    swap
    · exact ih c hc fun z j hj ↦ absurd j.isLt (by omega)
    let l : Fin m := ⟨k, hk⟩
    rw [← neg_eq_zero, ← hsweep c hc l]
    refine ih _ (hc.comp_sweepAdjacent l) fun z j hj hz ↦ ?_
    rcases (show (j : ℕ) = k + 1 ∨ k + 1 < j by omega) with hj' | hj'
    · obtain rfl : j = l.succ := Fin.ext hj'
      exact hc.comp_sweepAdjacent_mem hz
    · refine h _ j hj' ?_
      rwa [sweepAdjacent_apply_of_ne (Fin.ne_of_val_ne (by simp [l]; omega))
        (Fin.ne_of_val_ne (by simp [l]; omega))]

end Faces

end Cube
