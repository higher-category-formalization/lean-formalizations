module

import LeanFormalizations.Topology.CubeBoundaryExtension
import Mathlib.Tactic.FunProp

open scoped Topology unitInterval

-- The boundary of the interval moves from its original values to the constant zero map.
example :
    ∃ H : C(I × (I^(Fin 1)), I), (∀ x, H (0, x) = x 0) ∧
      ∀ t (x : Cube.boundary (Fin 1)),
        H (t, x.val) = Set.projIcc 0 1 zero_le_one ((x.val 0 : ℝ) * (1 - (t : ℝ))) := by
  let c : C(I^(Fin 1), I) := ⟨fun x => x 0, continuous_apply 0⟩
  let B : C(I × ↥(Cube.boundary (Fin 1)), I) :=
    ⟨fun p => Set.projIcc 0 1 zero_le_one ((p.2.val 0 : ℝ) * (1 - (p.1 : ℝ))),
      continuous_projIcc.comp
        ((continuous_subtype_val.comp ((continuous_apply 0).comp
          (continuous_subtype_val.comp continuous_snd))).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))⟩
  exact Cube.exists_boundary_homotopy_extension c B (fun x => by
    change Set.projIcc 0 1 zero_le_one ((x.val 0 : ℝ) * (1 - ((0 : I) : ℝ))) = x.val 0
    simp)

-- The initial cube is positive at the midpoint and vanishes at the two endpoints.
private noncomputable def moving : C(I × (I^(Fin 1)), ℝ) :=
  ⟨fun p => (p.2 0 : ℝ) * (1 - (p.2 0 : ℝ)) * (1 - (p.1 : ℝ)), by fun_prop⟩

example : ∃ c' : C(I^(Fin 1), ℝ),
    Set.range c' ⊆ {0} ∧ (moving.curry 0).HomotopicRel c' (Cube.boundary (Fin 1)) := by
  refine Cube.exists_boundary_fixed_compression moving (fun x => ?_) (fun t x => ?_)
  · change ((x 0 : ℝ) * (1 - (x 0 : ℝ)) * (1 - ((1 : I) : ℝ))) = 0
    simp
  · obtain ⟨i, hi⟩ := x.property
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    change ((x.val 0 : ℝ) * (1 - (x.val 0 : ℝ)) * (1 - (t : ℝ))) = 0
    rcases hi with h | h <;> simp [h]
