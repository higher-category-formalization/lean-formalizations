module

import LeanFormalizations.Topology.PointedRelativeExactness
import Mathlib.Tactic.NormNum

/-! The exact tail for the interval paired with both endpoints. -/

open scoped unitInterval Topology Topology.Homotopy

namespace PointedRelativeExactnessTests

universe u

private abbrev endpoints : Set (ULift.{u} I) :=
  {z | z.down = 0 ∨ z.down = 1}

private abbrev intervalPair : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of (ULift.{u} I)) endpoints, ⟨⟨1⟩, Or.inr rfl⟩⟩

private def crossing : RelGenLoop (Fin 0) intervalPair.{u} :=
  RelGenLoop.mk ⟨fun z => ⟨z.1⟩, Homeomorph.ulift.continuous_invFun.comp continuous_fst⟩
    (fun _ => ⟨⟨⟨0⟩, Or.inl rfl⟩, rfl⟩)
    (fun _ _ h => by
      rcases h with rfl | ⟨i, _⟩
      · rfl
      · exact Fin.elim0 i)

private theorem boundary_ne_const :
    RelHomotopySet.boundary (RelHomotopySet.mk crossing.{u}) ≠
      ⟦(GenLoop.const : Ω^ (Fin 0) intervalPair.{u}.pair.snd intervalPair.{u}.basepoint)⟧ := by
  rw [RelHomotopySet.boundary_mk]
  intro h
  obtain ⟨F⟩ := Quotient.exact h
  let t : I^(Fin 0) := Fin.elim0
  let g : I → I := fun r => (F (r, t)).val.down
  have hg : Continuous g :=
    Homeomorph.ulift.continuous_toFun.comp (continuous_subtype_val.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const)))
  have h0 : g 0 = 0 := by
    change (F (0, t)).val.down = 0
    rw [F.apply_zero]
    exact congrArg ULift.down (RelGenLoop.map_boundary_apply crossing t)
  have h1 : g 1 = 1 := by
    change (F (1, t)).val.down = 1
    rw [F.apply_one]
    rfl
  let half : I := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨r, hr⟩ := intermediate_value_univ 0 1 hg
    (show half ∈ Set.Icc (g 0) (g 1) by rw [h0, h1]; exact ⟨half.2.1, half.2.2⟩)
  rcases (F (r, t)).property with h0' | h1'
  · have h : (0 : ℝ) = 1 / 2 := congrArg Subtype.val (h0'.symm.trans hr)
    norm_num at h
  · have h : (1 : ℝ) = 1 / 2 := congrArg Subtype.val (h1'.symm.trans hr)
    norm_num at h

example : ∃ b : HomotopyGroup (Fin 0) intervalPair.{u}.pair.snd intervalPair.{u}.basepoint,
    b ≠ ⟦(GenLoop.const : Ω^ (Fin 0) intervalPair.{u}.pair.snd intervalPair.{u}.basepoint)⟧ ∧
    intervalPair.{u}.homotopyMap b =
      ⟦(GenLoop.const : Ω^ (Fin 0) intervalPair.{u}.pair.fst
        (intervalPair.{u}.pair.map intervalPair.{u}.basepoint))⟧ :=
  ⟨RelHomotopySet.boundary (RelHomotopySet.mk crossing), boundary_ne_const,
    RelHomotopySet.mem_range_boundary_iff.mp ⟨RelHomotopySet.mk crossing, rfl⟩⟩

example : RelHomotopySet.mk crossing.{u} ∉ Set.range RelHomotopySet.ofHomotopyGroup :=
  fun h => boundary_ne_const (RelHomotopySet.mem_range_ofHomotopyGroup_iff.mp h)

end PointedRelativeExactnessTests
