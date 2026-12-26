module

import LeanFormalizations.Topology.RelativeCubeBoundaryPair
import LeanFormalizations.Topology.RelativeCubeHomologyClass
import Mathlib.Tactic.NormNum

/-! Examples of relative cubes in degrees one and two. -/

open CategoryTheory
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


private def endpointVertex (s : I) (hs : s = 0 ∨ s = 1) :
    (Cube.boundaryPair.{u} 1).snd :=
  ⟨⟨fun _ => s⟩, ⟨0, hs⟩⟩

example :
    TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom endpointCube.{u})
      (endpointVertex 0 (Or.inl rfl)) = ⟨⟨0⟩, Or.inl rfl⟩ := by
  apply intervalPair.{u}.pair.isEmbedding_map.injective
  exact TopPair.Hom.w_apply _ _

example :
    TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom endpointCube.{u})
      (endpointVertex 1 (Or.inr rfl)) = intervalPair.{u}.basepoint := by
  apply intervalPair.{u}.pair.isEmbedding_map.injective
  exact TopPair.Hom.w_apply _ _

private abbrev squarePair : BasedTopPair.{u} :=
  ⟨TopPair.ofSubset (X := TopCat.of (ULift.{u} (I × I))) {z | z.down.1 = 0}, ⟨⟨(0, 0)⟩, rfl⟩⟩

private def tent (t : I) : I := min t (σ t)

@[local simp]
private theorem tent_zero : tent 0 = 0 := by simp [tent]

@[local simp]
private theorem tent_one : tent 1 = 0 := by simp [tent]

private theorem continuous_tent : Continuous tent :=
  continuous_id.min unitInterval.continuous_symm

/-- The parameter moves the distinguished face in the left edge of the square. -/
private def diskStage (r : I) : RelGenLoop (Fin 1) squarePair.{u} := by
  have ht : Continuous fun z : I × (I^(Fin 1)) => tent (z.2 0) :=
    continuous_tent.comp ((continuous_apply 0).comp continuous_snd)
  refine RelGenLoop.mk
    ⟨fun z => ⟨(min (tent z.1) (tent (z.2 0)), min (σ r) (min (σ z.1) (tent (z.2 0))))⟩,
      continuous_uliftUp.comp (((continuous_tent.comp continuous_fst).min ht).prodMk
        (continuous_const.min ((unitInterval.continuous_symm.comp continuous_fst).min ht)))⟩
    (fun t => ⟨⟨⟨(min (tent 0) (tent (t 0)), min (σ r) (min (σ 0) (tent (t 0))))⟩,
      by simp⟩, rfl⟩) ?_
  intro s t h
  change ULift.up (_, _) = ULift.up (0, 0)
  rcases h with rfl | ⟨i, hi⟩
  · simp
  · have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    rcases hi with h | h <;> simp [h]

private def diskHomotopy :
    RelGenLoop.Homotopy (diskStage.{u} 0) (diskStage.{u} 1) where
  toFun z := (diskStage.{u} z.1).val z.2
  continuous_toFun := by
    change Continuous (fun z : I × (I × (I^(Fin 1))) =>
      (ULift.up (min (tent z.2.1) (tent (z.2.2 0)),
        min (σ z.1) (min (σ z.2.1) (tent (z.2.2 0)))) : ULift.{u} (I × I)))
    have ht : Continuous fun z : I × (I × (I^(Fin 1))) => tent (z.2.2 0) :=
      continuous_tent.comp ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
    exact continuous_uliftUp.comp
      (((continuous_tent.comp (continuous_fst.comp continuous_snd)).min ht).prodMk
        ((unitInterval.continuous_symm.comp continuous_fst).min
          ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_snd)).min ht)))
  map_zero_left _ := rfl
  map_one_left _ := rfl
  prop' r := (diskStage.{u} r).property

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem tent_half : tent half = half := by
  have hs : σ half = half := by
    apply Subtype.ext
    change 1 - 1 / 2 = (1 : ℝ) / 2
    norm_num
  simp [tent, hs]

example : ((diskStage.{u} 0).val (half, fun _ => half)).down.1 = half := by
  change min (tent half) (tent half) = half
  simp [tent_half]

private theorem diskBoundary_moves :
    RelGenLoop.boundary (diskStage.{u} 0) (fun _ => half) ≠
      RelGenLoop.boundary (diskStage.{u} 1) (fun _ => half) := by
  intro h
  have he := congrArg squarePair.{u}.pair.map h
  rw [RelGenLoop.map_boundary_apply (diskStage.{u} 0),
    RelGenLoop.map_boundary_apply (diskStage.{u} 1)] at he
  have hm := congrArg (fun z : ULift.{u} (I × I) => z.down.2) he
  change min (σ 0) (min (σ 0) (tent half)) = min (σ 1) (min (σ 0) (tent half)) at hm
  simp only [unitInterval.symm_zero, unitInterval.symm_one, tent_half,
    min_eq_right (unitInterval.le_one'), min_eq_left (show (0 : I) ≤ half from unitInterval.nonneg')] at hm
  have hh : (1 : ℝ) / 2 = 0 := congrArg Subtype.val hm
  norm_num at hh

example : RelHomotopySet.mk (diskStage.{u} 0) = RelHomotopySet.mk (diskStage.{u} 1) :=
  RelHomotopySet.mk_eq_mk.mpr ⟨diskHomotopy⟩

example : TopPair.Homotopic (RelGenLoop.toCubeBoundaryPairHom (diskStage.{u} 0))
    (RelGenLoop.toCubeBoundaryPairHom (diskStage.{u} 1)) :=
  ⟨RelGenLoop.Homotopy.toCubeBoundaryPairHomotopy diskHomotopy⟩

/-- The two different boundary maps have the same homology image of an orientation. -/
example (z : (TopPair.toSSetPair.obj (Cube.boundaryPair.{u} 2)).homology
    (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) 2) :
    let p := RelGenLoop.toCubeBoundaryPairHom (diskStage.{u} 0)
    let q := RelGenLoop.toCubeBoundaryPairHom (diskStage.{u} 1)
    let R := AddCommGrpCat.of (ULift.{u} ℤ)
    TopPair.Hom.snd p ≠ TopPair.Hom.snd q ∧
      SSetPair.homologyMap (C := AddCommGrpCat.{u}) (TopPair.toSSetPair.map p) R 2 z =
        SSetPair.homologyMap (C := AddCommGrpCat.{u}) (TopPair.toSSetPair.map q) R 2 z := by
  intro p q R
  constructor
  · intro h
    let point : (Cube.boundaryPair.{u} 2).snd :=
      ⟨⟨Fin.cons (α := fun _ : Fin 2 => I) 0 (fun _ => half)⟩, ⟨0, Or.inl (by simp)⟩⟩
    have hp := congrArg (fun g => g point) h
    change TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom (diskStage.{u} 0)) point =
      TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom (diskStage.{u} 1)) point at hp
    apply diskBoundary_moves
    calc
      _ = TopPair.Hom.snd (RelGenLoop.toCubeBoundaryPairHom (diskStage.{u} 0)) point :=
        (RelGenLoop.toCubeBoundaryPairHom_snd_zero (diskStage.{u} 0) (fun _ => half)).symm
      _ = _ := hp
      _ = _ := RelGenLoop.toCubeBoundaryPairHom_snd_zero (diskStage.{u} 1) (fun _ => half)
  · have hq := RelHomotopySet.mk_eq_mk.mpr ⟨diskHomotopy.{u}⟩
    simpa only [RelHomotopySet.integralHomologyClass_mk] using
      congrArg (RelHomotopySet.integralHomologyClass z) hq

end BasedRelativeCubesTests
