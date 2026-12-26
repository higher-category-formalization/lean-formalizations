module

import LeanFormalizations.Topology.RelativeCubicalBoundaryWitness

open CategoryTheory Limits Set
open scoped unitInterval

private abbrev R := ULift.{1} ℤ

private abbrev interval : TopCat.{1} := TopCat.of (ULift.{1} I)

private abbrev pair : TopPair.{1} := TopPair.diag.obj interval

private def moving : SingularCube pair.fst 1 :=
  ⟨fun x => ⟨x 0⟩, continuous_uliftUp.comp (continuous_apply 0)⟩

example : moving (fun _ => 0) ≠ moving (fun _ => 1) := by
  intro h
  exact zero_ne_one (congrArg ULift.down h)

/-- A moving interval with its full image in the subspace of the identity pair. -/
example : ∃ (w : NormalizedCubicalChain pair.fst R 2)
    (v : NormalizedCubicalChain pair.snd R 1),
    NormalizedCubicalChain.ofCube pair.fst R moving =
      NormalizedCubicalChain.boundary pair.fst R 1 w + NormalizedCubicalChain.map R pair.map.hom 1 v := by
  have : Epi ((normalizedCubicalChainComplex R).map pair.map) := by
    change Epi ((normalizedCubicalChainComplex R).map (𝟙 interval))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  have hPair : IsZero (pair.cubicalChainComplex R) := isZero_cokernel_of_epi _
  have hHomology : IsZero ((pair.cubicalChainComplex R).homology 1) :=
    (HomologicalComplex.homologyFunctor _ _ 1).map_isZero hPair
  exact pair.exists_cubicalBoundary_add_map_of_isZero_homology moving
    (fun x _ => ⟨moving x, rfl⟩) hHomology
