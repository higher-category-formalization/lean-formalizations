/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import LeanFormalizations.Topology.PathCoverCompression

/-!
# Simple connectivity of a union of two open sets

If a space is covered by two open sets that are simply connected and whose intersection is path
connected, then it is simply connected. The proof moves each loop into the open set that contains
its base point by `Path.homotopicInto_of_openCover`, and then contracts it there.
-/

public section

open Set

namespace SimplyConnectedSpace

variable {X : Type*} [TopologicalSpace X]

/-- A path between two points of an open set `U` is homotopic, relative to its endpoints, to a path
inside `U`, provided `U` and an open set `V` cover the space, `V` is simply connected and
`U ∩ V` is path connected. -/
theorem exists_homotopic_range_subset_of_isOpen_union {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hcover : U ∪ V = univ) (hV' : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) {a b : X} (ha : a ∈ U) (hb : b ∈ U) (γ : Path a b) :
    ∃ δ : Path a b, range δ ⊆ U ∧ γ.Homotopic δ := by
  refine Path.homotopicInto_of_openCover (V := U) (W := fun _ : Unit => V) ?_ (fun _ => hV')
    (fun _ => by rwa [inter_comm]) (fun i j h => (h (Subsingleton.elim i j)).elim) ha hb γ
  intro x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact Or.inl (hU.mem_nhds hx)
  · exact Or.inr ⟨(), hV.mem_nhds hx⟩

/-- A loop in a simply connected open set is null-homotopic in the ambient space. -/
private theorem loop_homotopic_refl_of_range_subset {U : Set X} (hU : IsSimplyConnected U)
    {x : X} (γ : Path x x) (h : range γ ⊆ U) : γ.Homotopic (Path.refl x) := by
  obtain ⟨-, hnull⟩ := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hU
  obtain ⟨F, -⟩ := hnull x γ fun t => h ⟨t, rfl⟩
  exact ⟨F⟩

/-- If `U` and `V` are open, cover `X`, are simply connected, and `U ∩ V` is path connected, then
`X` is simply connected. The overlap is not required to be simply connected. -/
theorem of_isOpen_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hU' : IsSimplyConnected U) (hV' : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V)) :
    SimplyConnectedSpace X := by
  have hpc : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← hcover]
    exact hU'.isPathConnected.union hV'.isPathConnected hUV.nonempty
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hpc, fun x γ => ?_⟩
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hx | hx
  · obtain ⟨δ, hδ, hγδ⟩ :=
      exists_homotopic_range_subset_of_isOpen_union hU hV hcover hV' hUV hx hx γ
    exact hγδ.trans (loop_homotopic_refl_of_range_subset hU' δ hδ)
  · obtain ⟨δ, hδ, hγδ⟩ := exists_homotopic_range_subset_of_isOpen_union hV hU
      (by rwa [union_comm]) hU' (by rwa [inter_comm]) hx hx γ
    exact hγδ.trans (loop_homotopic_refl_of_range_subset hV' δ hδ)

end SimplyConnectedSpace
