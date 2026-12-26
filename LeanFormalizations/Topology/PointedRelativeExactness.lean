/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.BasedRelativeCubes

/-!
# Pointed-set exactness for a based topological pair

The absolute terms are Mathlib's generalized-loop quotients. The relative term is the quotient
of actual relative cubes, with the existing restriction to the free face as its boundary.
The `Option N` coordinates of an absolute cube split into a distinguished direction and the
face with coordinates `N`. Empty `N` gives the degree-one relative term and its degree-zero
boundary.

Adapted from Tau Ceti's [relative homotopy exact sequence](
https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/AlgebraicTopology/Homotopy/Relative/Exact.lean).
-/

@[expose] public section

open Set
open scoped unitInterval Topology Topology.Homotopy

universe u v

namespace BasedTopPair

variable {N : Type v} (X : BasedTopPair.{u})

/-- The given embedding postcomposed with a generalized loop in the subspace. -/
def mapGenLoop (p : Ω^ N X.pair.snd X.basepoint) :
    Ω^ N X.pair.fst (X.pair.map X.basepoint) :=
  ⟨X.pair.map.hom.comp p.val, fun t ht => congrArg X.pair.map (p.property t ht)⟩

@[simp]
theorem mapGenLoop_apply (p : Ω^ N X.pair.snd X.basepoint) (t : I^N) :
    X.mapGenLoop p t = X.pair.map (p t) := rfl

/-- The map induced by the embedding on Mathlib's absolute homotopy set. -/
def homotopyMap : HomotopyGroup N X.pair.snd X.basepoint →
    HomotopyGroup N X.pair.fst (X.pair.map X.basepoint) :=
  Quotient.map X.mapGenLoop
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h X.pair.map.hom)

@[simp]
theorem homotopyMap_mk (p : Ω^ N X.pair.snd X.basepoint) :
    X.homotopyMap ⟦p⟧ = ⟦X.mapGenLoop p⟧ := rfl

end BasedTopPair

namespace RelGenLoop

variable {N : Type v} {X : BasedTopPair.{u}}

/-- A relative cube null-homotopes the image of its free face in the ambient space. -/
theorem homotopic_map_boundary_const (p : RelGenLoop N X) :
    GenLoop.Homotopic (X.mapGenLoop (boundary p)) GenLoop.const :=
  ⟨{ toContinuousMap := p.val
     map_zero_left t := (map_boundary_apply p t).symm
     map_one_left t := apply_one p t
     prop' s t ht := by
       change p (s, t) = X.mapGenLoop (boundary p) t
       rw [apply_of_mem_boundary p s ht, BasedTopPair.mapGenLoop_apply, map_boundary_apply,
         apply_of_mem_boundary p 0 ht] }⟩

/-- A generalized loop in the subspace whose image is null-homotopic is the free face of
a relative cube. -/
theorem exists_boundary_eq {p : Ω^ N X.pair.snd X.basepoint}
    (h : GenLoop.Homotopic (X.mapGenLoop p) GenLoop.const) :
    ∃ q : RelGenLoop N X, boundary q = p := by
  obtain ⟨F⟩ := h
  refine ⟨mk F.toContinuousMap (fun t => ⟨p t, (F.apply_zero t).symm⟩) ?_, ?_⟩
  · intro s t hst
    rcases hst with rfl | ht
    · exact F.apply_one t
    · exact (F.eq_fst s ht).trans (congrArg X.pair.map (p.property t ht))
  · ext t
    apply X.pair.isEmbedding_map.injective
    rw [map_boundary_apply]
    exact F.apply_zero t

end RelGenLoop

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- The inclusion sends the boundary of a relative class to the distinguished absolute class. -/
theorem homotopyMap_boundary (a : RelHomotopySet N X) :
    X.homotopyMap a.boundary =
      ⟦(GenLoop.const : Ω^ N X.pair.fst (X.pair.map X.basepoint))⟧ := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [boundary_mk, BasedTopPair.homotopyMap_mk]
  exact Quotient.sound (RelGenLoop.homotopic_map_boundary_const p)

/-- Exactness at the subspace absolute term, including degree zero. -/
theorem mem_range_boundary_iff {b : HomotopyGroup N X.pair.snd X.basepoint} :
    b ∈ range (boundary (X := X)) ↔
      X.homotopyMap b = ⟦(GenLoop.const : Ω^ N X.pair.fst (X.pair.map X.basepoint))⟧ := by
  refine ⟨fun ⟨a, ha⟩ => ha ▸ homotopyMap_boundary a, ?_⟩
  induction b using Quotient.inductionOn with
  | h p =>
    intro h
    obtain ⟨q, hq⟩ := RelGenLoop.exists_boundary_eq (Quotient.exact h)
    exact ⟨mk q, by rw [boundary_mk, hq]⟩

end RelHomotopySet
