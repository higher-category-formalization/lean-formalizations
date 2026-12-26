module

import LeanFormalizations.Topology.BasedRelativeCubes
import Mathlib.Tactic.NormNum

/-! The interval relative to its endpoints gives a nontrivial class in degree one. -/

open scoped unitInterval Topology

namespace BasedRelativeCubesTests

universe u

private abbrev endpoints : Set (ULift.{u} I) :=
  {z | z.down = 0 ∨ z.down = 1}

private abbrev intervalPair : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of (ULift.{u} I)) endpoints, ⟨⟨1⟩, Or.inr rfl⟩⟩

private def endpointCube : RelGenLoop (Fin 0) intervalPair.{u} :=
  RelGenLoop.mk ⟨fun z => ⟨z.1⟩, Homeomorph.ulift.continuous_invFun.comp continuous_fst⟩
    (fun _ => ⟨⟨⟨0⟩, Or.inl rfl⟩, rfl⟩)
    (fun _ _ h => by
      rcases h with rfl | ⟨i, _⟩
      · rfl
      · exact Fin.elim0 i)

example (t : I^(Fin 0)) :
    RelGenLoop.boundary endpointCube.{u} t = ⟨⟨0⟩, Or.inl rfl⟩ := by
  apply intervalPair.{u}.pair.isEmbedding_map.injective
  exact RelGenLoop.map_boundary_apply endpointCube t

example : RelHomotopySet.mk endpointCube.{u} ≠ default := by
  intro h
  change RelHomotopySet.mk endpointCube.{u} = RelHomotopySet.mk RelGenLoop.const at h
  obtain ⟨F⟩ := RelHomotopySet.mk_eq_mk.mp h
  let t : I^(Fin 0) := Fin.elim0
  let g : I → I := fun r => (F (r, (0, t))).down
  have hg : Continuous g :=
    Homeomorph.ulift.continuous_toFun.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const))
  have h0 : g 0 = 0 := congrArg ULift.down (F.apply_zero (0, t))
  have h1 : g 1 = 1 := congrArg ULift.down (F.apply_one (0, t))
  let half : I := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨r, hr⟩ := intermediate_value_univ 0 1 hg
    (show half ∈ Set.Icc (g 0) (g 1) by rw [h0, h1]; exact ⟨half.2.1, half.2.2⟩)
  obtain ⟨a, ha⟩ := (F.prop r).1 t
  have hga : a.val.down = g r := congrArg ULift.down ha
  rcases a.property with ha0 | ha1
  · have hh : (0 : ℝ) = 1 / 2 :=
      congrArg Subtype.val (ha0.symm.trans (hga.trans hr))
    norm_num at hh
  · have hh : (1 : ℝ) = 1 / 2 :=
      congrArg Subtype.val (ha1.symm.trans (hga.trans hr))
    norm_num at hh

end BasedRelativeCubesTests
