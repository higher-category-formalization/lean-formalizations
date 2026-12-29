/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Homotopy extension for the full cube boundary

Project the cylinder from the point at height two above the centre of its bottom face.
The projection first meets either the bottom face or a side face. The sup radius used
in the projection is adapted from the Tau Ceti contributors'
[cube radius](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Topology/Homotopy/Cube/Radius.lean).
-/

public section

open Set
open scoped Topology unitInterval

namespace Cube

variable {N : Type*} [Fintype N]

private noncomputable def center : (I^N) := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def radius (x : (I^N)) : ℝ := 2 * dist x center

private theorem continuous_radius : Continuous (radius : (I^N) → ℝ) := by
  unfold radius
  fun_prop

omit [Fintype N] in
private theorem coord_dist (x : (I^N)) (i : N) :
    dist (x i) ((center : (I^N)) i) = |(x i : ℝ) - 1 / 2| := by
  rw [Subtype.dist_eq, Real.dist_eq]
  rfl

private theorem radius_le_one (x : (I^N)) : radius x ≤ 1 := by
  have h : dist x center ≤ 1 / 2 := by
    rw [dist_pi_le_iff (by norm_num)]
    intro i
    rw [coord_dist, abs_le]
    constructor <;> linarith [(x i).2.1, (x i).2.2]
  unfold radius
  linarith

private theorem radius_eq_one_of_mem_boundary {x : (I^N)} (hx : x ∈ boundary N) :
    radius x = 1 := by
  obtain ⟨i, hi⟩ := hx
  have h := dist_le_pi_dist x center i
  rw [coord_dist] at h
  have h' : (1 : ℝ) / 2 ≤ dist x center := by
    rcases hi with hi | hi <;> rw [hi] at h <;> norm_num at h <;> exact h
  refine le_antisymm (radius_le_one x) ?_
  unfold radius
  linarith

omit [Fintype N] in
/-- The full boundary, including the empty boundary of a zero-cube, is closed. -/
theorem isClosed_fullBoundary [Finite N] : IsClosed (boundary N) := by
  rw [show boundary N = ⋃ i : N, (fun x : (I^N) => x i) ⁻¹' ({0, 1} : Set I) by
    ext x
    simp [boundary]]
  have h : IsClosed ({0, 1} : Set I) := by
    rw [← singleton_union]
    exact isClosed_singleton.union isClosed_singleton
  exact isClosed_iUnion_of_finite fun i => h.preimage (continuous_apply i)

/-- The denominator of the radial projection. Its first term is the normalised
distance from the time coordinate to height two. -/
private noncomputable def denominator (p : I × (I^N)) : ℝ :=
  max (1 - (p.1 : ℝ) / 2) (radius p.2)

private theorem denominator_pos (p : I × (I^N)) : 0 < denominator p :=
  lt_of_lt_of_le (by linarith [p.1.2.2]) (le_max_left _ _)

private noncomputable def project (p : I × (I^N)) : I × (I^N) :=
  (projIcc 0 1 zero_le_one (2 * (1 - (1 - (p.1 : ℝ) / 2) / denominator p)),
    fun i => projIcc 0 1 zero_le_one (1 / 2 + ((p.2 i : ℝ) - 1 / 2) / denominator p))

private theorem continuous_project : Continuous (project : I × (I^N) → I × (I^N)) := by
  have htime : Continuous (fun p : I × (I^N) => 1 - (p.1 : ℝ) / 2) := by fun_prop
  have hden : Continuous (denominator : I × (I^N) → ℝ) :=
    htime.max (continuous_radius.comp continuous_snd)
  refine (continuous_projIcc.comp ?_).prodMk (continuous_pi fun i =>
    continuous_projIcc.comp (continuous_const.add (?_ : Continuous fun p : I × (I^N) =>
      ((p.2 i : ℝ) - 1 / 2) / denominator p)))
  · exact continuous_const.mul (continuous_const.sub (htime.div hden fun p => (denominator_pos p).ne'))
  · exact (show Continuous fun p : I × (I^N) => (p.2 i : ℝ) - 1 / 2 by fun_prop).div hden
      fun p => (denominator_pos p).ne'

private theorem project_eq_self (p : I × (I^N)) (h : denominator p = 1) : project p = p := by
  have ht : (2 : ℝ) * (1 - (1 - (p.1 : ℝ) / 2) / denominator p) = p.1 := by rw [h]; ring
  refine Prod.ext ?_ (funext fun i => ?_)
  · change projIcc 0 1 zero_le_one _ = p.1
    rw [ht]
    exact projIcc_val _ p.1
  · change projIcc 0 1 zero_le_one _ = p.2 i
    have hi : (1 : ℝ) / 2 + ((p.2 i : ℝ) - 1 / 2) / denominator p = p.2 i := by rw [h]; ring
    rw [hi]
    exact projIcc_val _ (p.2 i)

private theorem project_zero (x : (I^N)) : project (0, x) = (0, x) := by
  apply project_eq_self
  simpa [denominator] using max_eq_left (radius_le_one x)

private theorem project_boundary (t : I) {x : (I^N)} (hx : x ∈ boundary N) :
    project (t, x) = (t, x) := by
  apply project_eq_self
  have h : 1 - (t : ℝ) / 2 ≤ 1 := by linarith [t.2.1]
  simpa [denominator, radius_eq_one_of_mem_boundary hx] using h

private theorem project_mem (p : I × (I^N)) :
    (project p).1 = 0 ∨ (project p).2 ∈ boundary N := by
  by_cases h : radius p.2 ≤ 1 - (p.1 : ℝ) / 2
  · left
    have hd : denominator p = 1 - (p.1 : ℝ) / 2 := max_eq_left h
    change projIcc 0 1 zero_le_one _ = 0
    rw [projIcc_eq_zero, ← hd, div_self (denominator_pos p).ne']
    norm_num
  · right
    have hd : denominator p = radius p.2 := max_eq_right (le_of_not_ge h)
    have hr : 0 < dist p.2 center := by
      have hp := denominator_pos p
      rw [hd, radius] at hp
      linarith
    obtain ⟨i, hi⟩ := ((dist_pi_eq_iff hr).1 rfl).1
    rw [coord_dist, abs_eq (le_of_lt hr)] at hi
    refine ⟨i, ?_⟩
    change projIcc 0 1 zero_le_one _ = 0 ∨ projIcc 0 1 zero_le_one _ = 1
    rw [projIcc_eq_zero, projIcc_eq_one, hd, radius]
    have hhalf : dist p.2 center / (2 * dist p.2 center) = 1 / 2 := by
      field_simp [hr.ne']
    rcases hi with hi | hi
    · right
      rw [hi, hhalf]
      norm_num
    · left
      rw [hi, neg_div, hhalf]
      norm_num

/-- Extend a homotopy of the entire cube boundary from the given initial cube. -/
theorem exists_boundary_homotopy_extension {X : Type*} [TopologicalSpace X]
    (c : C((I^N), X)) (B : C(I × ↥(boundary N), X)) (compat : ∀ x : boundary N, B (0, x) = c x) :
    ∃ H : C(I × (I^N), X), (∀ x, H (0, x) = c x) ∧
      ∀ t (x : boundary N), H (t, x.val) = B (t, x) := by
  classical
  let S : Set (I × (I^N)) := {p | p.1 = 0}
  let T : Set (I × (I^N)) := Prod.snd ⁻¹' boundary N
  let glue (p : I × (I^N)) : X := if h : p.2 ∈ boundary N then B (p.1, ⟨p.2, h⟩) else c p.2
  have hS : ContinuousOn glue S := by
    apply (c.continuous.comp continuous_snd).continuousOn.congr
    intro p hp
    have hp₀ : p.1 = 0 := hp
    simp only [glue, hp₀]
    split
    · exact compat _
    · rfl
  have hT : ContinuousOn glue T := by
    have hcont : Continuous fun p : T => (p.val.1, (⟨p.val.2, p.property⟩ : boundary N)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : T.domRestrict glue = fun p : T => B (p.val.1, ⟨p.val.2, p.property⟩) := by
      funext p
      exact dite_eq_left p.property
    rw [heq]
    exact B.continuous.comp hcont
  have hglue : ContinuousOn glue (S ∪ T) :=
    hS.union_of_isClosed hT (isClosed_eq continuous_fst continuous_const)
      (isClosed_fullBoundary.preimage continuous_snd)
  refine ⟨⟨glue ∘ project, hglue.comp_continuous continuous_project project_mem⟩, ?_, ?_⟩
  · intro x
    change glue (project (0, x)) = c x
    rw [project_zero]
    simp only [glue]
    split
    · exact compat _
    · rfl
  · intro t x
    change glue (project (t, x.val)) = B (t, x)
    rw [project_boundary t x.property]
    exact dite_eq_left x.property

private noncomputable def interpolate (t a b : I) : I :=
  projIcc 0 1 zero_le_one ((1 - (t : ℝ)) * a + (t : ℝ) * b)

private theorem continuous_interpolate :
    Continuous fun p : I × (I × I) => interpolate p.1 p.2.1 p.2.2 :=
  continuous_projIcc.comp (by fun_prop)

private theorem interpolate_zero (a b : I) : interpolate 0 a b = a := by
  simp [interpolate]

private theorem interpolate_one (a b : I) : interpolate 1 a b = b := by
  simp [interpolate]

private theorem interpolate_self (t a : I) : interpolate t a a = a := by
  have h : (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (a : ℝ) = a := by ring
  simp [interpolate, h]

/-- A homotopy through maps taking the full boundary into a set, whose final map lands
entirely in that set, gives a deformation into the set fixing the original boundary. -/
theorem exists_boundary_fixed_compression {X : Type*} [TopologicalSpace X] {A : Set X}
    (F : C(I × (I^N), X)) (h₁ : ∀ x, F (1, x) ∈ A)
    (hB : ∀ t (x : boundary N), F (t, x.val) ∈ A) :
    ∃ c' : C((I^N), X), range c' ⊆ A ∧ (F.curry 0).HomotopicRel c' (boundary N) := by
  let r (x : (I^N)) : I × (I^N) := (σ (project (1, x)).1, (project (1, x)).2)
  have hr : Continuous r := by
    have hp : Continuous fun x : (I^N) => project (1, x) :=
      continuous_project.comp (continuous_const.prodMk continuous_id)
    exact (unitInterval.continuous_symm.comp (continuous_fst.comp hp)).prodMk
      (continuous_snd.comp hp)
  let D (p : I × (I^N)) : I × (I^N) :=
    (interpolate p.1 0 (r p.2).1, fun i => interpolate p.1 (p.2 i) ((r p.2).2 i))
  have hD : Continuous D := by
    have hr₁ : Continuous (fun p : I × (I^N) => (r p.2).1) :=
      continuous_fst.comp (hr.comp continuous_snd)
    have hr₂ : Continuous (fun p : I × (I^N) => (r p.2).2) :=
      continuous_snd.comp (hr.comp continuous_snd)
    exact (continuous_interpolate.comp (continuous_fst.prodMk (continuous_const.prodMk hr₁))).prodMk
      (continuous_pi fun i => continuous_interpolate.comp (continuous_fst.prodMk
        (((continuous_apply i).comp continuous_snd).prodMk ((continuous_apply i).comp hr₂))))
  let G : C(I × (I^N), X) := F.comp ⟨D, hD⟩
  have hD₁ (x : (I^N)) : D (1, x) = r x :=
    Prod.ext (interpolate_one _ _) (funext fun _ => interpolate_one _ _)
  refine ⟨G.curry 1, ?_, ⟨{
    toContinuousMap := G
    map_zero_left := ?_
    map_one_left := fun _ => rfl
    prop' := ?_ }⟩⟩
  · rintro _ ⟨x, rfl⟩
    change F (D (1, x)) ∈ A
    rw [hD₁]
    obtain hh | hh := project_mem (1, x)
    · simpa [r, hh] using h₁ (project (1, x)).2
    · exact hB (r x).1 ⟨(r x).2, hh⟩
  · intro x
    change F (D (0, x)) = F (0, x)
    exact congrArg F (Prod.ext (interpolate_zero _ _) (funext fun _ => interpolate_zero _ _))
  · intro t x hx
    change F (D (t, x)) = F (0, x)
    apply congrArg F
    have he : r x = (0, x) := by simp [r, project_boundary 1 hx]
    exact Prod.ext (by simp [D, he, interpolate_self])
      (funext fun i => by simp [D, he, interpolate_self])

end Cube
