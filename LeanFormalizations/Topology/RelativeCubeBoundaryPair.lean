/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.BasedRelativeCubes

/-!
# Relative cubes as maps of pairs

A representative in degree `n + 1` defines an actual map from the pair of the
`(n + 1)`-cube and its full boundary. A relative homotopy gives a homotopy of the
resulting maps of pairs.

Adapted from the Tau Ceti contributors' [relative cube pair map](
https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/AlgebraicTopology/Homotopy/Relative/Hurewicz.lean).
Here the construction uses Mathlib's topological pairs and has no homology imports.
-/

@[expose] public section

open CategoryTheory
open scoped unitInterval Topology

universe u

namespace Cube

/-- The topological pair consisting of the finite cube and its full boundary, lifted to
the universe of the target spaces. -/
abbrev boundaryPair (d : ℕ) : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (ULift.{u} (I^(Fin d)))) {z | z.down ∈ Cube.boundary (Fin d)}

/-- Split off the first coordinate of a finite cube. -/
def splitFirst (n : ℕ) : ULift.{u} (I^(Fin (n + 1))) ≃ₜ I × (I^(Fin n)) where
  toEquiv := (Equiv.ulift : ULift.{u} (I^(Fin (n + 1))) ≃ (I^(Fin (n + 1)))).trans
    (Fin.consEquiv (fun _ : Fin (n + 1) => I)).symm
  continuous_toFun := by
    change Continuous (fun z : ULift.{u} (I^(Fin (n + 1))) => (z.down 0, Fin.tail z.down))
    exact ((continuous_apply 0).comp continuous_uliftDown).prodMk
      (continuous_pi fun j => (continuous_apply j.succ).comp continuous_uliftDown)
  continuous_invFun := by
    change Continuous (fun z : I × (I^(Fin n)) => ULift.up (Fin.cons (α := fun _ => I) z.1 z.2))
    refine continuous_uliftUp.comp (continuous_pi fun j => ?_)
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cons_zero] using (continuous_fst : Continuous fun z : I × (I^(Fin n)) => z.1)
    · simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply i).comp
        (continuous_snd : Continuous fun z : I × (I^(Fin n)) => z.2)

@[simp]
theorem splitFirst_apply {n : ℕ} (z : ULift.{u} (I^(Fin (n + 1)))) :
    splitFirst n z = (z.down 0, Fin.tail z.down) :=
  rfl

end Cube

namespace RelGenLoop

variable {n : ℕ} {X : BasedTopPair.{u}}

/-- A relative cube takes every point on the full boundary to the embedded subspace. -/
theorem apply_mem_range_of_mem_fullBoundary (p : RelGenLoop (Fin n) X)
    {z : I^(Fin (n + 1))} (hz : z ∈ Cube.boundary (Fin (n + 1))) :
    p (z 0, Fin.tail z) ∈ Set.range X.pair.map := by
  obtain ⟨i, hi⟩ := hz
  refine Fin.cases ?_ (fun j hj => ?_) i hi
  · rintro (h | h)
    · rw [h]
      exact apply_zero_mem_range p _
    · rw [h, apply_one]
      exact Set.mem_range_self _
  · rw [apply_of_mem_boundary p _ (show Fin.tail z ∈ Cube.boundary (Fin n) from ⟨j, hj⟩)]
    exact Set.mem_range_self _

/-- The original relative cube in the `Fin (n + 1)` coordinate presentation. -/
def cubeMap (p : RelGenLoop (Fin n) X) : C((Cube.boundaryPair.{u} (n + 1)).fst, X.pair.fst) :=
  p.val.comp ⟨Cube.splitFirst n, (Cube.splitFirst n).continuous⟩

/-- The actual map from the full-boundary pair, with ambient component given by the
original cube after splitting its first coordinate. -/
noncomputable def toCubeBoundaryPairHom (p : RelGenLoop (Fin n) X) :
    Cube.boundaryPair.{u} (n + 1) ⟶ X.pair :=
  TopPair.ofHom (TopCat.ofHom (cubeMap p))
    (TopCat.ofHom (X.pair.liftContinuousMap
      ((cubeMap p).comp ((Cube.boundaryPair.{u} (n + 1)).map).hom)
      (fun z => apply_mem_range_of_mem_fullBoundary p z.property)))
    (by
      ext z
      exact X.pair.map_liftContinuousMap_apply _ _ z)

@[simp]
theorem toCubeBoundaryPairHom_fst (p : RelGenLoop (Fin n) X) :
    TopPair.Hom.fst (toCubeBoundaryPairHom p) = TopCat.ofHom (cubeMap p) :=
  rfl

@[simp]
theorem toCubeBoundaryPairHom_fst_apply (p : RelGenLoop (Fin n) X)
    (z : (Cube.boundaryPair.{u} (n + 1)).fst) :
    TopPair.Hom.fst (toCubeBoundaryPairHom p) z = p (z.down 0, Fin.tail z.down) :=
  rfl

/-- The boundary component strictly agrees with the original cube after inclusion. -/
@[reassoc]
theorem toCubeBoundaryPairHom_comm (p : RelGenLoop (Fin n) X) :
    TopPair.Hom.snd (toCubeBoundaryPairHom p) ≫ X.pair.map =
      (Cube.boundaryPair.{u} (n + 1)).map ≫ TopCat.ofHom (cubeMap p) :=
  TopPair.Hom.w _

/-- The restriction of the full boundary map to its distinguished face is the based cube
in the subspace. -/
theorem toCubeBoundaryPairHom_snd_zero (p : RelGenLoop (Fin n) X) (t : I^(Fin n)) :
    TopPair.Hom.snd (toCubeBoundaryPairHom p)
      ⟨⟨Fin.cons (α := fun _ => I) 0 t⟩, ⟨0, Or.inl (by simp)⟩⟩ = RelGenLoop.boundary p t := by
  let z : (Cube.boundaryPair.{u} (n + 1)).snd :=
    ⟨⟨Fin.cons (α := fun _ => I) 0 t⟩, ⟨0, Or.inl (by simp)⟩⟩
  apply X.pair.isEmbedding_map.injective
  calc
    X.pair.map (TopPair.Hom.snd (toCubeBoundaryPairHom p) z) =
        TopPair.Hom.fst (toCubeBoundaryPairHom p) ((Cube.boundaryPair.{u} (n + 1)).map z) :=
      TopPair.Hom.w_apply (toCubeBoundaryPairHom p) z
    _ = p (0, t) := by
      change p (Fin.cons (α := fun _ => I) 0 t 0, Fin.tail (Fin.cons (α := fun _ => I) 0 t)) =
        p (0, t)
      rw [Fin.cons_zero, Fin.tail_cons]
    _ = X.pair.map (RelGenLoop.boundary p t) := (map_boundary_apply p t).symm

/-- A homotopy through relative cubes gives a homotopy of their actual maps of pairs. -/
noncomputable def Homotopy.toCubeBoundaryPairHomotopy {p q : RelGenLoop (Fin n) X}
    (F : Homotopy p q) : TopPair.Homotopy (toCubeBoundaryPairHom p) (toCubeBoundaryPairHom q) := by
  let G : C(I × (Cube.boundaryPair.{u} (n + 1)).snd, X.pair.fst) :=
    ⟨fun z => F (z.1, Cube.splitFirst n z.2.val),
      F.continuous.comp (continuous_fst.prodMk
        ((Cube.splitFirst n).continuous.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have hG (z : I × (Cube.boundaryPair.{u} (n + 1)).snd) : G z ∈ Set.range X.pair.map :=
    apply_mem_range_of_mem_fullBoundary ⟨_, F.prop z.1⟩ z.2.property
  refine
    { fst := F.toHomotopy.compContinuousMap ⟨Cube.splitFirst n, (Cube.splitFirst n).continuous⟩
      snd :=
        { toContinuousMap := X.pair.liftContinuousMap G hG
          map_zero_left := fun z => X.pair.isEmbedding_map.injective ?_
          map_one_left := fun z => X.pair.isEmbedding_map.injective ?_ }
      w := ?_ }
  · rw [ContinuousMap.toFun_eq_coe, TopPair.map_liftContinuousMap_apply, TopPair.Hom.w_apply]
    exact F.apply_zero _
  · rw [ContinuousMap.toFun_eq_coe, TopPair.map_liftContinuousMap_apply, TopPair.Hom.w_apply]
    exact F.apply_one _
  · ext z
    exact (X.pair.map_liftContinuousMap_apply G hG (TopCat.I.homeomorph z.2, z.1)).symm

theorem Homotopic.toCubeBoundaryPairHom {p q : RelGenLoop (Fin n) X} (h : Homotopic p q) :
    TopPair.Homotopic (RelGenLoop.toCubeBoundaryPairHom p) (RelGenLoop.toCubeBoundaryPairHom q) :=
  h.map Homotopy.toCubeBoundaryPairHomotopy

end RelGenLoop
