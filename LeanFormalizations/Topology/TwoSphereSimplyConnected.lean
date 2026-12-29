/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere

import LeanFormalizations.Topology.OpenCoverSimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The two-sphere is simply connected

The unit sphere in `EuclideanSpace ℝ (Fin 3)` is covered by the complements of two antipodal poles.
Each complement is homeomorphic to the Euclidean plane by stereographic projection, hence
contractible. The overlap is the complement of both poles, which stereographic projection from one
pole identifies with the punctured plane, a path connected set. The gluing theorem
`SimplyConnectedSpace.of_isOpen_union` then proves that the sphere is simply connected.
-/

public section

open Set Metric Module

namespace TwoSphere

/-- The rank-three Euclidean space has the dimension required by stereographic projection. -/
instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The unit sphere `S²` in `ℝ³`. -/
abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private theorem ne_neg (v : S2) : v ≠ -v := by
  intro h
  have h0 : (v : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have := congrArg Subtype.val h
    simpa [eq_neg_iff_add_eq_zero, ← two_smul ℝ (v : EuclideanSpace ℝ (Fin 3))] using this
  have hv := v.2
  simp [h0] at hv

/-- The complement of a pole of `S²` is simply connected. -/
theorem isSimplyConnected_compl_singleton (v : S2) : IsSimplyConnected ({v}ᶜ : Set S2) := by
  let e := stereographic' 2 v
  have hs : e.source = {v}ᶜ := stereographic'_source v
  have ht : e.target = univ := stereographic'_target v
  let h : ({v}ᶜ : Set S2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.setCongr hs.symm).trans (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
  exact h.toHomotopyEquiv.simplyConnectedSpace

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Stereographic projection from `-v` sends `v` to the origin. -/
private theorem stereographic'_neg_apply (v : S2) : stereographic' 2 (-v) v = 0 := by
  dsimp [stereographic']
  simp only [EmbeddingLike.map_eq_zero_iff]
  exact stereographic_neg_apply v

/-- The complement of two antipodal poles of `S²` is path connected: stereographic projection
identifies it with the punctured plane. -/
theorem isPathConnected_compl_pair (v : S2) : IsPathConnected ({-v}ᶜ ∩ {v}ᶜ : Set S2) := by
  let e := stereographic' 2 (-v)
  have hs : e.source = {-v}ᶜ := stereographic'_source (-v)
  have ht : e.target = univ := stereographic'_target (-v)
  have hv : v ∈ e.source := by rw [hs]; exact ne_neg v
  have hpunct : IsPathConnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0
  have himage : e.symm '' {0}ᶜ = {-v}ᶜ ∩ {v}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hx : e.symm z ∈ e.source := e.map_target (by rw [ht]; trivial)
      refine ⟨by rwa [← hs], fun hxv => hz ?_⟩
      have : e (e.symm z) = z := e.right_inv (by rw [ht]; trivial)
      rw [← this, show e.symm z = v from hxv]
      exact stereographic'_neg_apply v
    · rintro ⟨hx, hxv⟩
      rw [← hs] at hx
      refine ⟨e x, fun h0 => hxv ?_, e.left_inv hx⟩
      exact e.injOn hx hv ((show e x = 0 from h0).trans (stereographic'_neg_apply v).symm)
  rw [← himage]
  exact hpunct.image' (e.continuousOn_symm.mono (by rw [ht]; exact subset_univ _))

/-- The open complements of two antipodal poles cover `S²`. -/
theorem compl_union_compl (v : S2) : ({-v}ᶜ ∪ {v}ᶜ : Set S2) = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x = v
  · exact Or.inl (by simpa [hx] using ne_neg v)
  · exact Or.inr hx

/-- The two-sphere `S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` is simply connected. -/
theorem simplyConnectedSpace_sphere :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let v : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  exact SimplyConnectedSpace.of_isOpen_union (U := {-v}ᶜ) (V := {v}ᶜ)
    isOpen_compl_singleton isOpen_compl_singleton (compl_union_compl v)
    (isSimplyConnected_compl_singleton (-v)) (isSimplyConnected_compl_singleton v)
    (isPathConnected_compl_pair v)

end TwoSphere
