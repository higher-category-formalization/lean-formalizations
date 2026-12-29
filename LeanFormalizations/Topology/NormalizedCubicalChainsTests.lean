module

import LeanFormalizations.Topology.NormalizedCubicalChains

open scoped unitInterval

private abbrev R := ULift.{1} ℤ

private def square : SingularCube (Fin 2 → I) 2 := ContinuousMap.id _

private def movingEdge : SingularCube (Fin 2 → I) 1 := square.face 0 0

private theorem movingEdge_moves :
    movingEdge (fun _ ↦ 0) ≠ movingEdge (fun _ ↦ 1) := by
  intro h
  have h' := congrFun h (0 : Fin 1).succ
  norm_num [movingEdge, square, SingularCube.face_apply, Fin.insertNth_zero'] at h'

example : ¬ SingularCube.IsDegenerate movingEdge := by
  rintro ⟨i, hi⟩
  have hi' : i = 0 := Subsingleton.elim _ _
  subst i
  apply movingEdge_moves
  have h := hi (fun _ ↦ 0) 1
  have hu : Function.update (fun _ : Fin 1 ↦ (0 : I)) 0 1 = fun _ ↦ 1 := by
    funext i
    have : i = 0 := Subsingleton.elim _ _
    simp [this]
  simpa only [hu, eq_comm] using h

example : NormalizedCubicalChain.ofCube _ R (movingEdge.degeneracy 0) = 0 :=
  NormalizedCubicalChain.ofCube_eq_zero _ (SingularCube.isDegenerate_degeneracy _ _)

example :
    NormalizedCubicalChain.boundary _ R 0 (NormalizedCubicalChain.boundary _ R 1
      (NormalizedCubicalChain.ofCube _ R square)) = 0 :=
  LinearMap.congr_fun (NormalizedCubicalChain.boundary_boundary (X := Fin 2 → I) R 0)
    (NormalizedCubicalChain.ofCube _ R square)
