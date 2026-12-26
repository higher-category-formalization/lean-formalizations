module

import LeanFormalizations.Topology.RelativeCubeFaceRelation

open scoped unitInterval Topology

noncomputable section

private def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- At the same time coordinate, the square sweep visits different boundary paths. -/
example : Cube.squareSweep (0, quarter) = (half, 0) ∧
    Cube.squareSweep (1, quarter) = (0, half) := by
  exact ⟨Cube.squareSweep_apply_zero_left_of_half (by norm_num [quarter, half]),
    Cube.squareSweep_apply_one_left_of_half (by norm_num [quarter, half])⟩

private def diagonalSquare : C(I^Fin 2, I) where
  toFun z := Set.Icc.convexComb (z 0) (z 1) half
  continuous_toFun := by fun_prop

private theorem diagonalSquare_edges : Cube.EdgesMapTo (Set.univ : Set I) diagonalSquare := by
  exact Cube.edgesMapTo_iff.2 fun _ _ _ _ _ ↦ Set.mem_univ _

/-- The moving square is collapsed at its second-coordinate ends by the actual adjacent sweep. -/
example (z : I^Fin 2) (h : z (Fin.succ (0 : Fin 1)) = 1) :
    diagonalSquare (Cube.sweepAdjacent (0 : Fin 1) z) = 1 := by
  have hh : (Cube.sweepAdjacent (0 : Fin 1) z) 0 = 1 := by
    change Cube.cubeOnSquare (0 : Fin 1).castSucc (0 : Fin 1).succ Cube.squareSweep z
      (0 : Fin 1).castSucc = 1
    rw [Cube.cubeOnSquare_apply_left (0 : Fin 1).castSucc_lt_succ.ne, h]
    simp
  have hs : (Cube.sweepAdjacent (0 : Fin 1) z) (Fin.succ (0 : Fin 1)) = 1 := by
    change Cube.cubeOnSquare (0 : Fin 1).castSucc (0 : Fin 1).succ Cube.squareSweep z
      (0 : Fin 1).succ = 1
    rw [Cube.cubeOnSquare_apply_right, h]
    simp
  change Set.Icc.convexComb ((Cube.sweepAdjacent (0 : Fin 1) z) 0)
    ((Cube.sweepAdjacent (0 : Fin 1) z) 1) half = 1
  have hOne : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := Fin.ext rfl
  rw [hOne] at hs
  rw [hh, hs, Set.Icc.convexComb_eq]

example : Cube.EdgesMapTo (Set.univ : Set I)
    (diagonalSquare.comp (Cube.sweepAdjacent (0 : Fin 1))) :=
  diagonalSquare_edges.comp_sweepAdjacent _
