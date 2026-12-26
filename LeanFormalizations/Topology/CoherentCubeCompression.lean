/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.RelativeCubeCompression
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coherent deformation of cubes into a subspace

Extend the previously chosen homotopies of the faces across each cube. Below the
compression bound, the faces are stationary before the new deformation begins.
A degenerate cube inherits its homotopy from a face in a redundant coordinate.
This makes the deformation compatible with faces and degeneracies.

Adapted from the Tau Ceti contributors'
[coherent cubical homotopies](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Singular/Cubical/CoherentHomotopy.lean)
and [cubical deformation](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Singular/Cubical/Compression/Deformation.lean).
The cube-coordinate identities are from their
[singular cube API](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Singular/Cubical/Basic.lean)
and [tuple API](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Data/Fin/Basic.lean).
-/

public section

noncomputable section

open Set unitInterval
open scoped Topology unitInterval

universe u

namespace Cube

variable {X : Type*} [TopologicalSpace X]

/-- Insert a fixed coordinate into a cube. Inserting `0` or `1` includes a full face. -/
abbrev insertFace {m : ℕ} (i : Fin (m + 1)) (t : I) : C(Fin m → I, Fin (m + 1) → I) :=
  ⟨fun x => i.insertNth t x, continuous_const.finInsertNth i continuous_id⟩

/-- Two insertions commute with the corresponding relabeling of coordinates. -/
private theorem insertTwo {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : I)
    (x : Fin n → I) :
    (i.insertNth a (j.insertNth b x) : Fin (n + 2) → I) =
      (i.succAbove j).insertNth b ((j.predAbove i).insertNth a x) := by
  rw [Fin.eq_insertNth_iff]
  constructor
  · simp
  · funext k
    rcases Fin.eq_self_or_eq_succAbove (j.predAbove i) k with rfl | ⟨l, rfl⟩
    · simp only [Fin.removeNth, Fin.succAbove_succAbove_predAbove, Fin.insertNth_apply_same]
    · simp only [Fin.removeNth, Fin.succAbove_succAbove_succAbove_predAbove,
        Fin.insertNth_apply_succAbove]

namespace CubeMap

private def face {m : ℕ} (i : Fin (m + 1)) (t : I) (c : C(Fin (m + 1) → I, X)) : C(Fin m → I, X) :=
  c.comp (insertFace i t)

@[simp]
private theorem face_apply {m : ℕ} (i : Fin (m + 1)) (t : I) (c : C(Fin (m + 1) → I, X))
    (x : Fin m → I) : face i t c x = c (i.insertNth t x) := rfl

/-- A face of a cube takes its values among those of the cube. -/
private theorem range_face_subset {n : ℕ} (i : Fin (n + 1)) (t : I) (c : C(Fin (n + 1) → I, X)) :
    Set.range (face i t c) ⊆ Set.range c := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (face_apply i t c x).symm⟩

/-- The cubical identity: a face of a face, in the other order. -/
private theorem face_face {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : I)
    (c : C(Fin (n + 2) → I, X)) :
    face j b (face i a c) = face (j.predAbove i) a (face (i.succAbove j) b c) := by
  ext x
  simp only [face_apply]
  rw [insertTwo]

/-- A cube is **degenerate at the coordinate `i`** when it does not depend on it. -/
private abbrev IsDegenerateAt {n : ℕ} (c : C(Fin n → I, X)) (i : Fin n) : Prop :=
  ∀ (x : Fin n → I) (t : I), c (Function.update x i t) = c x

/-- A cube is **degenerate** when it does not depend on at least one of its coordinates (Massey's
convention). -/
private abbrev IsDegenerate {n : ℕ} (c : C(Fin n → I, X)) : Prop :=
  ∃ i, IsDegenerateAt c i

private theorem isDegenerateAt_iff {n : ℕ} {c : C(Fin n → I, X)} {i : Fin n} :
    IsDegenerateAt c i ↔ ∀ (x : Fin n → I) (t : I), c (Function.update x i t) = c x :=
  Iff.rfl

private theorem isDegenerate_iff {n : ℕ} {c : C(Fin n → I, X)} :
    IsDegenerate c ↔ ∃ i, IsDegenerateAt c i :=
  Iff.rfl

@[simp]
private theorem IsDegenerateAt.apply_update {n : ℕ} {c : C(Fin n → I, X)} {i : Fin n}
    (h : IsDegenerateAt c i) (x : Fin n → I) (t : I) : c (Function.update x i t) = c x :=
  h x t

/-- The two faces of a cube in a coordinate it does not depend on coincide. -/
private theorem face_eq_of_isDegenerateAt {n : ℕ} {c : C(Fin (n + 1) → I, X)} {i : Fin (n + 1)}
    (h : IsDegenerateAt c i) (t t' : I) : face i t c = face i t' c := by
  ext x
  have := h (i.insertNth t' x) t
  rwa [Fin.update_insertNth, ← face_apply, ← face_apply] at this

/-- If a cube does not depend on its coordinate `j.succAbove k`, then its faces in the coordinate
`j` do not depend on their coordinate `k`. -/
private theorem IsDegenerateAt.face_succAbove {n : ℕ} {c : C(Fin (n + 1) → I, X)} {j : Fin (n + 1)}
    {k : Fin n} (h : IsDegenerateAt c (j.succAbove k)) (t : I) : IsDegenerateAt (face j t c) k :=
  fun x s ↦ by rw [face_apply, face_apply, Fin.insertNth_update, h]


end CubeMap

/-- Deleting the coordinate `i` of the cube, as a continuous map `Iᵐ⁺¹ → Iᵐ`. -/
private def removeNthCM {m : ℕ} (i : Fin (m + 1)) : C(Fin (m + 1) → I, Fin m → I) :=
  ⟨i.removeNth, continuous_pi fun _ ↦ continuous_apply _⟩

variable (X) in
/-- **Coherent homotopies of the singular `m`-cubes of `X`**: a homotopy of every singular `m`-cube
`c`, with time as the first coordinate, starting at `c`, such that the homotopy of a cube not
depending on a coordinate does not depend on it either, and such that for every `(m + 1)`-cube the
homotopies of its faces agree where two faces meet. -/
structure CoherentCubeHomotopies (m : ℕ) where
  /-- The homotopy of the singular cube `c`. -/
  homotopy : C(Fin m → I, X) → C(I × (Fin m → I), X)
  /-- The homotopy of `c` starts at `c`. -/
  homotopy_zero : ∀ c y, homotopy c (0, y) = c y
  /-- If `c` does not depend on a coordinate, then neither does its homotopy at any time. -/
  isDegenerateAt_curry : ∀ (c : C(Fin m → I, X)) (i : Fin m),
    (∀ x t, c (Function.update x i t) = c x) →
    ∀ (s : I) (x : Fin m → I) (t : I),
      homotopy c (s, Function.update x i t) = homotopy c (s, x)
  /-- The homotopies of the faces of an `(m + 1)`-cube agree where two faces meet. -/
  coherent : ∀ (c : C(Fin (m + 1) → I, X)) (i j : Fin (m + 1)) (t u : I), (t = 0 ∨ t = 1) →
    (u = 0 ∨ u = 1) → ∀ z z' : Fin m → I, (i.insertNth t z : Fin (m + 1) → I) = j.insertNth u z' →
      ∀ s, homotopy (c.comp (insertFace i t)) (s, z) =
        homotopy (c.comp (insertFace j u)) (s, z')

namespace CoherentCubeHomotopies

attribute [simp] homotopy_zero

/-- The time `k / (k + 1)`. The inductive deformations of singular cubes make the homotopies of the
cubes of dimension `k` stationary from time `threshold (k + 1)` on, strictly before those of the
cubes of dimension `k + 1`, which leaves room for a further deformation in between. -/
private def threshold (k : ℕ) : I :=
  ⟨k / (k + 1), div_nonneg k.cast_nonneg (by positivity),
    div_le_one_of_le₀ (by linarith) (by positivity)⟩

/-- The thresholds increase strictly with the dimension. -/
private theorem threshold_lt_succ (k : ℕ) : threshold k < threshold (k + 1) := by
  rw [← Subtype.coe_lt_coe, threshold, threshold]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Every threshold is strictly before the end of the homotopies. -/
private theorem threshold_lt_one (k : ℕ) : threshold k < 1 := by
  rw [← Subtype.coe_lt_coe, threshold, Set.Icc.coe_one, div_lt_one (by positivity)]
  linarith

variable {m : ℕ} (L : CoherentCubeHomotopies X m)

include L

/-- The homotopy of the boundary of an `(m + 1)`-cube glued from the homotopies of its faces. -/
private def boundaryHomotopy (c : C(Fin (m + 1) → I, X)) : C(I × Cube.boundary (Fin (m + 1)), X) where
  toFun q := homotopy L (CubeMap.face q.2.2.choose (q.2.1 q.2.2.choose) c)
    (q.1, q.2.2.choose.removeNth q.2.1)
  continuous_toFun := by
    let e : Bool → I := fun b ↦ if b then 1 else 0
    let F : Fin (m + 1) × Bool → Set (I × Cube.boundary (Fin (m + 1))) :=
      fun jb ↦ {q | (q.2 : Fin (m + 1) → I) jb.1 = e jb.2}
    have hclosed (jb : Fin (m + 1) × Bool) : IsClosed (F jb) := by
      have hcoord : Continuous fun q : I × Cube.boundary (Fin (m + 1)) => q.2.val jb.1 :=
        (continuous_apply jb.1).comp (continuous_subtype_val.comp continuous_snd)
      exact isClosed_eq hcoord continuous_const
    refine (locallyFinite_of_finite F).continuous ?_ hclosed fun jb ↦ ?_
    · refine Set.eq_univ_of_forall fun q ↦ Set.mem_iUnion.2 ?_
      obtain ⟨j, hj⟩ := q.2.2
      rcases hj with hj | hj
      exacts [⟨(j, false), hj⟩, ⟨(j, true), hj⟩]
    · let H : C(I × (Fin m → I), X) := homotopy L (CubeMap.face jb.1 (e jb.2) c)
      have harg : Continuous
          (fun q : I × Cube.boundary (Fin (m + 1)) => (q.1, jb.1.removeNth q.2.val)) :=
        continuous_fst.prodMk
          ((removeNthCM jb.1).continuous.comp (continuous_subtype_val.comp continuous_snd))
      refine (H.continuous.comp harg).continuousOn.congr ?_
      intro q hq
      have hq : (q.2 : Fin (m + 1) → I) jb.1 = e jb.2 := hq
      refine coherent L c _ jb.1 _ _ q.2.2.choose_spec (by cases jb.2 <;> simp [e]) _ _ ?_ q.1
      rw [Fin.insertNth_self_removeNth, ← hq, Fin.insertNth_self_removeNth]

/-- The glued boundary homotopy is read off any face containing the point. -/
private theorem boundaryHomotopy_apply (c : C(Fin (m + 1) → I, X)) (s : I)
    (y : Cube.boundary (Fin (m + 1)))
    (j : Fin (m + 1)) (hj : (y : Fin (m + 1) → I) j = 0 ∨ (y : Fin (m + 1) → I) j = 1) :
    boundaryHomotopy L c (s, y) = homotopy L (CubeMap.face j ((y : Fin (m + 1) → I) j) c)
      (s, j.removeNth (y : Fin (m + 1) → I)) :=
  coherent L c _ j _ _ y.2.choose_spec hj _ _
    (by rw [Fin.insertNth_self_removeNth, Fin.insertNth_self_removeNth]) s

/-- The glued boundary homotopy of `c` starts at the restriction of `c` to the boundary. -/
@[simp]
private theorem boundaryHomotopy_zero (c : C(Fin (m + 1) → I, X)) (y : Cube.boundary (Fin (m + 1))) :
    boundaryHomotopy L c (0, y) = c y := by
  obtain ⟨j, hj⟩ := y.2
  rw [boundaryHomotopy_apply L c 0 y j hj, homotopy_zero L, CubeMap.face_apply,
    Fin.insertNth_self_removeNth]

/-- The homotopy of an `(m + 1)`-cube `c` read off its face in the coordinate `k`, forgetting that
coordinate. When `c` does not depend on its coordinate `k`, this is a homotopy of `c`. -/
private def degenerateHomotopy (c : C(Fin (m + 1) → I, X)) (k : Fin (m + 1)) :
    C(I × (Fin (m + 1) → I), X) :=
  (homotopy L (CubeMap.face k 0 c)).comp ⟨fun p => (p.1, k.removeNth p.2),
    continuous_fst.prodMk ((removeNthCM k).continuous.comp continuous_snd)⟩

/-- Unfolding of `CoherentCubeHomotopies.degenerateHomotopy`. -/
@[simp]
private theorem degenerateHomotopy_apply (c : C(Fin (m + 1) → I, X)) (k : Fin (m + 1)) (s : I)
    (y : Fin (m + 1) → I) :
    degenerateHomotopy L c k (s, y) = homotopy L (CubeMap.face k 0 c) (s, k.removeNth y) :=
  (rfl)

/-- If `c` does not depend on its coordinate `k`, the homotopy read off its face in that coordinate
restricts on each face of `c` to the homotopy of that face. -/
private theorem degenerateHomotopy_insertNth {c : C(Fin (m + 1) → I, X)} {k : Fin (m + 1)}
    (hk : CubeMap.IsDegenerateAt c k) (i : Fin (m + 1)) {t : I} (ht : t = 0 ∨ t = 1) (s : I)
    (z : Fin m → I) :
    degenerateHomotopy L c k (s, i.insertNth t z) =
      homotopy L (CubeMap.face i t c) (s, z) := by
  rw [degenerateHomotopy_apply]
  rcases eq_or_ne i k with rfl | hik
  · rw [Fin.removeNth_insertNth, CubeMap.face_eq_of_isDegenerateAt hk 0 t]
  -- Move the coordinate `k` of the point to `0`, which changes neither side.
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hik.symm
  have hz := isDegenerateAt_curry L (CubeMap.face i t c) k' (hk.face_succAbove t) s z 0
  rw [← hz, ← Fin.removeNth_update (i.succAbove k') 0, ← Fin.insertNth_update]
  refine coherent L c _ i 0 t (Or.inl rfl) ht _ _ ?_ s
  rw [Fin.insertNth_removeNth, Function.update_eq_self_iff]
  simp

/-- The homotopy read off a face does not depend on any coordinate the cube does not depend on. -/
private theorem isDegenerateAt_curry_degenerateHomotopy {c : C(Fin (m + 1) → I, X)}
    {k j : Fin (m + 1)} (hj : CubeMap.IsDegenerateAt c j) (s : I) :
    CubeMap.IsDegenerateAt ((degenerateHomotopy L c k).curry s) j := by
  refine CubeMap.isDegenerateAt_iff.2 fun y r ↦ ?_
  simp only [ContinuousMap.curry_apply, degenerateHomotopy_apply]
  rcases eq_or_ne j k with rfl | hjk
  · rw [Fin.removeNth_update]
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
  rw [Fin.removeNth_update_succAbove]
  exact isDegenerateAt_curry L (CubeMap.face k 0 c) j' (hj.face_succAbove 0) s _ r

/-- **Coherence in the next dimension.** Homotopies `G` of the `(m + 1)`-cubes that restrict on
every face of a cube to the homotopy of that face are coherent: for every `(m + 2)`-cube, the
homotopies `G` of its faces agree where two faces meet. -/
private theorem coherent_of_homotopy_insertNth (G : C(Fin (m + 1) → I, X) → C(I × (Fin (m + 1) → I), X))
    (hG : ∀ (c : C(Fin (m + 1) → I, X)) (i : Fin (m + 1)) {t : I}, (t = 0 ∨ t = 1) → ∀ s z,
      G c (s, i.insertNth t z) = homotopy L (CubeMap.face i t c) (s, z))
    (c : C(Fin (m + 1 + 1) → I, X)) (i j : Fin (m + 1 + 1)) (t u : I) (ht : t = 0 ∨ t = 1)
    (hu : u = 0 ∨ u = 1) (z z' : Fin (m + 1) → I)
    (h : (i.insertNth t z : Fin (m + 1 + 1) → I) = j.insertNth u z') (s : I) :
    G (CubeMap.face i t c) (s, z) = G (CubeMap.face j u c) (s, z') := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨rfl, rfl⟩ := Fin.insertNth_injective2 h
    rfl
  -- Two distinct faces of `c` meet in a face of codimension two, which is a face of each.
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hij
  have hzj : z j' = u := by simpa using congrFun h (i.succAbove j')
  have hzi : t = z' i' := by
    have := congrFun h ((i.succAbove j').succAbove i')
    rwa [Fin.insertNth_apply_succAbove, hi', Fin.insertNth_apply_same] at this
  obtain ⟨w, rfl⟩ : ∃ w, z = j'.insertNth u w :=
    ⟨j'.removeNth z, by rw [← hzj, Fin.insertNth_self_removeNth]⟩
  obtain ⟨w', rfl⟩ : ∃ w', z' = i'.insertNth t w' :=
    ⟨i'.removeNth z', by rw [hzi, Fin.insertNth_self_removeNth]⟩
  rw [hG _ j' hu, hG _ i' ht, CubeMap.face_face]
  rw [insertTwo] at h
  exact coherent L _ _ _ t t ht ht _ _ (Fin.insertNth_injective2 h).2 s

end CoherentCubeHomotopies

open CoherentCubeHomotopies

variable {A : Set X} {n : ℕ}

/-! ### Extending the deformation over a single cube -/

variable (hA : ∀ m : ℕ, m < n → ∀ c : C(Fin m → I, X),
  MapsTo c (Cube.boundary (Fin m)) A →
    ∃ c' : C(Fin m → I, X), range c' ⊆ A ∧ c.HomotopicRel c' (Cube.boundary (Fin m)))

include hA in
/-- **The inductive step for a single cube.** Let `c` be a singular `m`-cube and `B` a homotopy of
its restriction to the boundary of the cube. Then `B` extends to a homotopy of `c`. If moreover
`m < n`, and `B` ends in `A` and is stationary from time `threshold m` on, then the extension can
be chosen to end at a cube with values in `A` and to be stationary from time `threshold (m + 1)`
on. -/
private lemma exists_extension {m : ℕ} (c : C(Fin m → I, X))
    (B : C(I × Cube.boundary (Fin m), X)) (hB₀ : ∀ y, B (0, y) = c y)
    (hB₁ : m < n → ∀ y, B (1, y) ∈ A)
    (hB : m < n → ∀ s : I, threshold m ≤ s → ∀ y, B (s, y) = B (1, y)) :
    ∃ G : C(I × (Fin m → I), X), (∀ y, G (0, y) = c y) ∧
      (∀ s (y : Cube.boundary (Fin m)), G (s, y) = B (s, y)) ∧
      (m < n → ∀ y, G (1, y) ∈ A) ∧
      (m < n → ∀ s : I, threshold (m + 1) ≤ s → ∀ y, G (s, y) = G (1, y)) := by
  obtain ⟨G₀, hG₀, hG₀B⟩ := exists_boundary_homotopy_extension c B hB₀
  by_cases hm : m < n
  swap
  · exact ⟨G₀, hG₀, hG₀B, fun h ↦ absurd h hm, fun h ↦ absurd h hm⟩
  replace hB₁ := hB₁ hm
  replace hB := hB hm
  -- At time `a` the extension sends the boundary into `A`; compress it into `A` during the times
  -- `[a, b]`, relative to the boundary.
  set a := threshold m
  set b := threshold (m + 1)
  have hab : (a : ℝ) < b := threshold_lt_succ m
  have hBa (y : Cube.boundary (Fin m)) : G₀ (a, y) = B (1, y) := (hG₀B a y).trans (hB a le_rfl y)
  obtain ⟨c', hc', ⟨K⟩⟩ := hA m hm (G₀.curry a) fun y hy ↦ by
    simpa [hBa ⟨y, hy⟩] using hB₁ ⟨y, hy⟩
  let ψ : C(I, I) := ⟨fun s ↦ Set.projIcc 0 1 zero_le_one (((s : ℝ) - a) / (b - a)),
    continuous_projIcc.comp (by fun_prop)⟩
  have hψ₀ {s : I} (hs : (s : ℝ) ≤ a) : ψ s = 0 :=
    Set.projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hψ₁ {s : I} (hs : (b : ℝ) ≤ s) : ψ s = 1 :=
    Set.projIcc_of_right_le zero_le_one ((one_le_div (by linarith)).2 (by linarith))
  have hb1 : ¬ ((1 : I) : ℝ) ≤ a := not_le.2 (threshold_lt_one m)
  refine ⟨⟨fun q ↦ if (q.1 : ℝ) ≤ a then G₀ q else K (ψ q.1, q.2), ?_⟩, fun y ↦ ?_,
    fun s y ↦ ?_, fun _ y ↦ ?_, fun _ s hs y ↦ ?_⟩
  · refine Continuous.if_le G₀.continuous (by fun_prop) (by fun_prop) continuous_const
      fun q hq ↦ ?_
    rw [hψ₀ hq.le, K.apply_zero]
    exact congrArg G₀ (Prod.ext (Subtype.ext hq) rfl)
  · change (if ((0 : I) : ℝ) ≤ a then G₀ (0, y) else K (ψ 0, y)) = c y
    rw [ite_eq_left (show ((0 : I) : ℝ) ≤ a from a.2.1), hG₀]
  · dsimp only [ContinuousMap.coe_mk]
    split_ifs with hs
    · exact hG₀B s y
    · rw [K.eq_fst _ y.2, ContinuousMap.curry_apply, hBa]
      exact (hB s (Subtype.coe_le_coe.1 (not_le.1 hs).le) y).symm
  · simp only [ContinuousMap.coe_mk, hb1, ite_false]
    rw [hψ₁ b.2.2, K.apply_one]
    exact hc' ⟨y, rfl⟩
  · have hs' : ¬ (s : ℝ) ≤ a := not_le.2 (hab.trans_le (Subtype.coe_le_coe.mpr hs))
    simp only [ContinuousMap.coe_mk, hs', hb1, ite_false]
    rw [hψ₁ (Subtype.coe_le_coe.mpr hs), hψ₁ b.2.2]

/-! ### Deforming all cubes of one dimension -/

variable (A n) in
/-- Homotopies of all singular `m`-cubes, into `A` if `m < n`, with the properties maintained by
the inductive construction on top of coherence. -/
private structure Level (m : ℕ) extends CoherentCubeHomotopies X m where
  apply_of_range_subset : ∀ c : C(Fin m → I, X), range c ⊆ A → ∀ s y, homotopy c (s, y) = c y
  apply_one_mem : m < n → ∀ c y, homotopy c (1, y) ∈ A
  apply_of_le : m < n → ∀ c (s : I), threshold (m + 1) ≤ s → ∀ y,
    homotopy c (s, y) = homotopy c (1, y)

namespace Level

variable {m : ℕ}

private lemma bdry_one_mem (L : Level A n m) (c : C(Fin (m + 1) → I, X))
    (hm : m + 1 < n) (y : Cube.boundary (Fin (m + 1))) :
    boundaryHomotopy L.toCoherentCubeHomotopies c (1, y) ∈ A := by
  obtain ⟨j, hj⟩ := y.2
  rw [boundaryHomotopy_apply L.toCoherentCubeHomotopies c 1 y j hj]
  exact L.apply_one_mem (m.le_succ.trans_lt hm) _ _

private lemma bdry_of_le (L : Level A n m) (c : C(Fin (m + 1) → I, X))
    (hm : m + 1 < n) (s : I) (hs : threshold (m + 1) ≤ s)
    (y : Cube.boundary (Fin (m + 1))) :
    boundaryHomotopy L.toCoherentCubeHomotopies c (s, y) =
      boundaryHomotopy L.toCoherentCubeHomotopies c (1, y) := by
  obtain ⟨j, hj⟩ := y.2
  rw [boundaryHomotopy_apply L.toCoherentCubeHomotopies c s y j hj,
    boundaryHomotopy_apply L.toCoherentCubeHomotopies c 1 y j hj]
  exact L.apply_of_le (m.le_succ.trans_lt hm) _ s hs _

include hA

open Classical in
/-- The homotopies of the `(m + 1)`-cubes: constant on cubes with values in `A`, read off a face on
degenerate cubes, and otherwise extended from the glued homotopies of the faces. -/
private def nextH (L : Level A n m) (c : C(Fin (m + 1) → I, X)) : C(I × (Fin (m + 1) → I), X) :=
  if range c ⊆ A then c.comp ContinuousMap.snd
  else if hd : CubeMap.IsDegenerate c then
    degenerateHomotopy L.toCoherentCubeHomotopies c (CubeMap.isDegenerate_iff.1 hd).choose
  else (exists_extension hA c (boundaryHomotopy L.toCoherentCubeHomotopies c)
    (boundaryHomotopy_zero L.toCoherentCubeHomotopies c) (L.bdry_one_mem c) (L.bdry_of_le c)).choose

private lemma nextH_of_range_subset (L : Level A n m) {c : C(Fin (m + 1) → I, X)}
    (hc : range c ⊆ A) (s : I) (y : Fin (m + 1) → I) : nextH hA L c (s, y) = c y := by
  simp [nextH, hc]

private lemma nextH_of_isDegenerate (L : Level A n m) {c : C(Fin (m + 1) → I, X)}
    (hc : ¬ range c ⊆ A) (hd : CubeMap.IsDegenerate c) :
    nextH hA L c =
      degenerateHomotopy L.toCoherentCubeHomotopies c (CubeMap.isDegenerate_iff.1 hd).choose := by
  simp [nextH, hc, hd]

private lemma nextH_spec (L : Level A n m) {c : C(Fin (m + 1) → I, X)} (hc : ¬ range c ⊆ A)
    (hd : ¬ CubeMap.IsDegenerate c) :
    let G := nextH hA L c
    (∀ y, G (0, y) = c y) ∧
      (∀ s (y : Cube.boundary (Fin (m + 1))),
        G (s, y) = boundaryHomotopy L.toCoherentCubeHomotopies c (s, y)) ∧
      (m + 1 < n → ∀ y, G (1, y) ∈ A) ∧
      (m + 1 < n → ∀ s : I, threshold (m + 1 + 1) ≤ s → ∀ y,
        G (s, y) = G (1, y)) := by
  simp only [nextH, hc, hd, dite_false, ite_false]
  exact (exists_extension hA c (boundaryHomotopy L.toCoherentCubeHomotopies c)
    (boundaryHomotopy_zero L.toCoherentCubeHomotopies c) (L.bdry_one_mem c) (L.bdry_of_le c)).choose_spec

/-- The homotopies of the `(m + 1)`-cubes restrict on faces to the homotopies of the faces. -/
private lemma nextH_insertNth (L : Level A n m) (c : C(Fin (m + 1) → I, X)) (i : Fin (m + 1))
    {t : I} (ht : t = 0 ∨ t = 1) (s : I) (z : Fin m → I) :
    nextH hA L c (s, i.insertNth t z) = L.homotopy (CubeMap.face i t c) (s, z) := by
  by_cases hr : range c ⊆ A
  · rw [nextH_of_range_subset hA L hr,
      L.apply_of_range_subset _ ((CubeMap.range_face_subset i t c).trans hr),
      CubeMap.face_apply]
  by_cases hd : CubeMap.IsDegenerate c
  · rw [nextH_of_isDegenerate hA L hr hd,
      degenerateHomotopy_insertNth L.toCoherentCubeHomotopies
        (CubeMap.isDegenerate_iff.1 hd).choose_spec i ht]
  have hy : (i.insertNth t z : Fin (m + 1) → I) ∈ Cube.boundary (Fin (m + 1)) :=
    ⟨i, by rwa [Fin.insertNth_apply_same]⟩
  rw [(nextH_spec hA L hr hd).2.1 s ⟨_, hy⟩,
    boundaryHomotopy_apply L.toCoherentCubeHomotopies c s ⟨_, hy⟩ i (by simpa using ht)]
  simp

/-- The `(m + 1)`-st level of the construction, built from the `m`-th. -/
private def next (L : Level A n m) : Level A n (m + 1) where
  homotopy := nextH hA L
  homotopy_zero c y := by
    by_cases hr : range c ⊆ A
    · exact nextH_of_range_subset hA L hr 0 y
    by_cases hd : CubeMap.IsDegenerate c
    · rw [nextH_of_isDegenerate hA L hr hd, degenerateHomotopy_apply, L.homotopy_zero,
        CubeMap.face_apply, Fin.insertNth_removeNth]
      exact (CubeMap.isDegenerate_iff.1 hd).choose_spec.apply_update y 0
    · exact (nextH_spec hA L hr hd).1 y
  apply_of_range_subset _ hc s y := nextH_of_range_subset hA L hc s y
  apply_one_mem hm c y := by
    by_cases hr : range c ⊆ A
    · rw [nextH_of_range_subset hA L hr]
      exact hr ⟨y, rfl⟩
    by_cases hd : CubeMap.IsDegenerate c
    · rw [nextH_of_isDegenerate hA L hr hd, degenerateHomotopy_apply]
      exact L.apply_one_mem (m.le_succ.trans_lt hm) _ _
    · exact (nextH_spec hA L hr hd).2.2.1 hm y
  isDegenerateAt_curry c j hj s z r := by
    by_cases hr : range c ⊆ A
    · simp only [nextH_of_range_subset hA L hr]
      exact hj z r
    · have hd : CubeMap.IsDegenerate c := ⟨j, hj⟩
      rw [nextH_of_isDegenerate hA L hr hd]
      exact isDegenerateAt_curry_degenerateHomotopy L.toCoherentCubeHomotopies
        (k := (CubeMap.isDegenerate_iff.1 hd).choose)
        (show CubeMap.IsDegenerateAt c j from hj) s z r
  apply_of_le hm c s hs y := by
    by_cases hr : range c ⊆ A
    · rw [nextH_of_range_subset hA L hr, nextH_of_range_subset hA L hr]
    by_cases hd : CubeMap.IsDegenerate c
    · rw [nextH_of_isDegenerate hA L hr hd, degenerateHomotopy_apply, degenerateHomotopy_apply]
      exact L.apply_of_le (m.le_succ.trans_lt hm) _ s ((threshold_lt_succ (m + 1)).le.trans hs) _
    · exact (nextH_spec hA L hr hd).2.2.2 hm s hs y
  coherent :=
    coherent_of_homotopy_insertNth L.toCoherentCubeHomotopies (nextH hA L)
      fun c i _ ht ↦ nextH_insertNth hA L c i ht

end Level

include hA in
private lemma exists_extension_zero (c : C(Fin 0 → I, X)) :
    ∃ G : C(I × (Fin 0 → I), X), (∀ y, G (0, y) = c y) ∧ (0 < n → ∀ y, G (1, y) ∈ A) ∧
      (0 < n → ∀ s : I, threshold (0 + 1) ≤ s → ∀ y, G (s, y) = G (1, y)) := by
  -- The boundary of the `0`-cube is empty, so any homotopy of it will do.
  have hb (y : Cube.boundary (Fin 0)) : False := by
    obtain ⟨i, _⟩ := y.property
    exact i.elim0
  obtain ⟨G, hG₀, -, hG⟩ := exists_extension hA c
    ⟨fun q ↦ (hb q.2).elim, continuous_of_const fun q ↦ (hb q.2).elim⟩ (fun y ↦ (hb y).elim)
    (fun _ y ↦ (hb y).elim) fun _ _ _ y ↦ (hb y).elim
  exact ⟨G, hG₀, hG⟩

open Classical in
/-- The homotopies of points: constant on the points of `A`, and otherwise, if `0 < n`, a path into
`A` reaching it by time `1 / 2`. -/
private def baseH (c : C(Fin 0 → I, X)) : C(I × (Fin 0 → I), X) :=
  if range c ⊆ A then c.comp ContinuousMap.snd else (exists_extension_zero hA c).choose

include hA in
private lemma baseH_of_range_subset {c : C(Fin 0 → I, X)} (hc : range c ⊆ A) (s : I)
    (y : Fin 0 → I) : baseH hA c (s, y) = c y := by
  simp [baseH, hc]

include hA in
private lemma baseH_spec {c : C(Fin 0 → I, X)} (hc : ¬ range c ⊆ A) :
    let G := baseH hA c
    (∀ y, G (0, y) = c y) ∧ (0 < n → ∀ y, G (1, y) ∈ A) ∧
      (0 < n → ∀ s : I, threshold (0 + 1) ≤ s → ∀ y, G (s, y) = G (1, y)) := by
  simp only [baseH, hc, ite_false]
  exact (exists_extension_zero hA c).choose_spec

/-- The `0`-th level of the construction. -/
private def base : Level A n 0 where
  homotopy := baseH hA
  homotopy_zero c y := by
    by_cases hr : range c ⊆ A
    · exact baseH_of_range_subset hA hr 0 y
    · exact (baseH_spec hA hr).1 y
  apply_of_range_subset _ hc s y := baseH_of_range_subset hA hc s y
  apply_one_mem hn c y := by
    by_cases hr : range c ⊆ A
    · rw [baseH_of_range_subset hA hr]
      exact hr ⟨y, rfl⟩
    · exact (baseH_spec hA hr).2.1 hn y
  isDegenerateAt_curry _ i := i.elim0
  apply_of_le hn c s hs y := by
    by_cases hr : range c ⊆ A
    · rw [baseH_of_range_subset hA hr, baseH_of_range_subset hA hr]
    · exact (baseH_spec hA hr).2.2 hn s hs y
  coherent c i j t u _ _ z z' h s := by
    obtain rfl : i = j := Fin.ext (by omega)
    obtain ⟨rfl, rfl⟩ := Fin.insertNth_injective2 h
    rfl

/-- All levels of the construction, built by recursion on the dimension. -/
private def levels : ∀ m, Level A n m
  | 0 => base hA
  | m + 1 => (levels m).next hA

/-! ### The deformation -/

variable (A n) in
/-- A **deformation of the singular cubes of `X` into `A` below dimension `n`**: a homotopy of
every singular cube `c`, with time as the first coordinate, starting at `c`, and ending at a cube
with values in `A` when the dimension of `c` is less than `n`. The homotopies are compatible with
faces and degeneracies, and fix the cubes that already have values in `A`. -/
structure SubspaceCubeDeformation where
  /-- The homotopy deforming the singular cube `c`. -/
  homotopy {m : ℕ} (c : C(Fin m → I, X)) : C(I × (Fin m → I), X)
  /-- The homotopy of `c` starts at `c`. -/
  homotopy_zero {m : ℕ} (c : C(Fin m → I, X)) (y : Fin m → I) : homotopy c (0, y) = c y
  /-- The homotopy of a cube of dimension less than `n` ends at a cube with values in `A`. -/
  homotopy_one_mem {m : ℕ} (hm : m < n) (c : C(Fin m → I, X)) (y : Fin m → I) :
    homotopy c (1, y) ∈ A
  /-- The homotopy of a face of `c` is the restriction of the homotopy of `c` to that face. -/
  homotopy_insertNth {m : ℕ} (c : C(Fin (m + 1) → I, X)) (i : Fin (m + 1)) {t : I}
    (ht : t = 0 ∨ t = 1) (s : I) (z : Fin m → I) :
    homotopy c (s, i.insertNth t z) = homotopy (c.comp (insertFace i t)) (s, z)
  /-- If `c` does not depend on a coordinate, then neither does its homotopy at any time. -/
  homotopy_update {m : ℕ} {c : C(Fin m → I, X)} {i : Fin m}
    (hc : ∀ z r, c (Function.update z i r) = c z) (s : I) (z : Fin m → I) (r : I) :
    homotopy c (s, Function.update z i r) = homotopy c (s, z)
  /-- The homotopy of a cube with values in `A` is constant. -/
  homotopy_of_range_subset {m : ℕ} {c : C(Fin m → I, X)} (hc : range c ⊆ A) (s : I)
    (y : Fin m → I) : homotopy c (s, y) = c y

attribute [simp] SubspaceCubeDeformation.homotopy_zero SubspaceCubeDeformation.homotopy_insertNth
  SubspaceCubeDeformation.homotopy_of_range_subset

/-- **Below dimension `n`, the singular cubes deform into a compressible subspace.** If every
singular cube of `X` of dimension less than `n` with boundary in `A` is homotopic, relative to the
boundary of the cube, to a cube with values in `A`, then there is a deformation of the singular
cubes of `X` into `A` below dimension `n`, compatible with faces and degeneracies and fixing the
cubes with values in `A`. -/
def subspaceCubeDeformation : SubspaceCubeDeformation A n where
  homotopy {m} c := (levels hA m).homotopy c
  homotopy_zero {m} c y := (levels hA m).homotopy_zero c y
  homotopy_one_mem {m} hm c y := (levels hA m).apply_one_mem hm c y
  homotopy_insertNth {m} c i _ ht s z := Level.nextH_insertNth hA (levels hA m) c i ht s z
  homotopy_update {m} c i hc s z r := (levels hA m).isDegenerateAt_curry c i hc s z r
  homotopy_of_range_subset {m} c hc s y := (levels hA m).apply_of_range_subset c hc s y

/-- The homotopy of a degenerate cube is obtained by forgetting the same coordinate
in the homotopy of the lower-dimensional cube. -/
theorem SubspaceCubeDeformation.homotopy_removeNth (D : SubspaceCubeDeformation A n)
    {m : ℕ} (c : C(Fin m → I, X)) (i : Fin (m + 1)) (s : I) (z : Fin (m + 1) → I) :
    D.homotopy (c.comp ⟨i.removeNth, continuous_pi fun _ => continuous_apply _⟩) (s, z) =
      D.homotopy c (s, i.removeNth z) := by
  let c' : C(Fin (m + 1) → I, X) := c.comp ⟨i.removeNth, continuous_pi fun _ => continuous_apply _⟩
  change D.homotopy c' (s, z) = _
  have h (x : Fin (m + 1) → I) (t : I) : c' (Function.update x i t) = c' x := by
    change c (i.removeNth (Function.update x i t)) = c (i.removeNth x)
    rw [Fin.removeNth_update]
  have hf : c'.comp (insertFace i 0) = c := by
    apply ContinuousMap.ext
    intro x
    change c (i.removeNth (i.insertNth (α := fun _ => I) 0 x)) = c x
    rw [Fin.removeNth_insertNth]
  rw [← D.homotopy_update h s z 0, ← Fin.insertNth_removeNth,
    D.homotopy_insertNth c' i (Or.inl rfl), hf]

/-- If the faces are below the compression bound, the endpoint cube takes its
full boundary into the subspace. -/
theorem SubspaceCubeDeformation.mapsTo_boundary (D : SubspaceCubeDeformation A n)
    {m : ℕ} (hm : m < n) (c : C(Fin (m + 1) → I, X)) :
    MapsTo ((D.homotopy c).curry 1) (boundary (Fin (m + 1))) A := by
  intro z hz
  obtain ⟨i, hi⟩ := hz
  change D.homotopy c (1, z) ∈ A
  rw [← Fin.insertNth_self_removeNth i z, D.homotopy_insertNth c i hi]
  exact D.homotopy_one_mem hm _ _

/-- From the component and lower relative homotopy conditions, choose cube
homotopies compatible with faces and degeneracies that fix the subspace cubes. -/
def relativeCubeDeformation {Y : BasedTopPair.{u}} [PathConnectedSpace Y.pair.snd] {d : ℕ}
    (h₀ : ∀ x : Y.pair.fst, ∃ a : Y.pair.snd, Joined (Y.pair.map a) x)
    (h : ∀ k : ℕ, k + 1 < d → Subsingleton (RelHomotopySet (Fin k) Y)) :
    SubspaceCubeDeformation (range Y.pair.map) d :=
  subspaceCubeDeformation fun _ hm => exists_homotopicRel_range_subset_below h₀ h hm

end Cube
