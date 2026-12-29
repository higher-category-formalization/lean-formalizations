module

import LeanFormalizations.Topology.RelativeCubeClassUniqueness
import LeanFormalizations.Topology.RelativeCubePairClass

open CategoryTheory Set
open scoped Topology unitInterval

noncomputable section

local instance : ContractibleSpace I :=
  (contractible_iff_id_nullhomotopic I).mpr ⟨0, ⟨{
    toFun := fun r ↦ Icc.convexComb r.2 0 r.1
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ Icc.convexComb_zero _ _
    map_one_left := fun z ↦ Icc.convexComb_one _ _ }⟩⟩

private abbrev intervalPair : BasedTopPair := ⟨TopPair.of (𝟙 (TopCat.of I)) Topology.IsEmbedding.id, (0 : I)⟩

local instance : SimplyConnectedSpace intervalPair.pair.snd := by
  change SimplyConnectedSpace I
  exact SimplyConnectedSpace.ofContractible I

private def crossing : RelGenLoop (Fin 0) intervalPair :=
  RelGenLoop.mk ⟨fun w ↦ σ w.1, unitInterval.continuous_symm.comp continuous_fst⟩
    (fun _ ↦ ⟨(1 : I), unitInterval.symm_zero.symm⟩) (by
      rintro s z (rfl | ⟨i, _⟩)
      · change σ (1 : I) = 0
        exact unitInterval.symm_one
      · exact i.elim0)

private def bump (t : I) : I := Icc.convexComb t 0 t

private def movingHomotopy : crossing.val.HomotopyWith
    (RelGenLoop.const : RelGenLoop (Fin 0) intervalPair).val
    (fun f ↦ MapsTo f (Cube.productBoundary 0) (range intervalPair.pair.map)) where
  toFun r := Icc.convexComb (σ r.2.1) (bump r.1) r.1
  continuous_toFun := by unfold bump; fun_prop
  map_zero_left w := by
    change Icc.convexComb (σ w.1) (bump 0) 0 = crossing.val w
    refine (Icc.convexComb_zero _ _).trans ?_
    have h : crossing.val w = σ w.1 := by
      unfold crossing
      exact RelGenLoop.mk_apply _ _ _ w
    exact h.symm
  map_one_left w := by
    change Icc.convexComb (σ w.1) (bump 1) 1 = (RelGenLoop.const : RelGenLoop (Fin 0) intervalPair).val w
    have hFrom : Icc.convexComb (σ w.1) (bump 1) 1 = (0 : I) := by simp [bump]
    have hTarget : (RelGenLoop.const : RelGenLoop (Fin 0) intervalPair).val w = (0 : I) :=
      RelGenLoop.const_apply (X := intervalPair) w
    exact hFrom.trans hTarget.symm
  prop' := fun t w _ ↦ ⟨Icc.convexComb (σ w.1) (bump t) t, rfl⟩

/-- An actual pair homotopy moves the top face at intermediate time. -/
example : movingHomotopy (⟨1 / 2, by norm_num, by norm_num⟩, (1, fun i ↦ i.elim0)) ≠ (0 : I) := by
  intro h
  have h := congrArg Subtype.val h
  change (Icc.convexComb (σ (1 : I)) (bump ⟨1 / 2, by norm_num, by norm_num⟩)
    ⟨1 / 2, by norm_num, by norm_num⟩ : ℝ) = 0 at h
  norm_num [bump, Icc.coe_convexComb] at h

example : RelGenLoop.Homotopic crossing (RelGenLoop.const : RelGenLoop (Fin 0) intervalPair) :=
  RelGenLoop.homotopic_of_fullBoundary_homotopic ⟨movingHomotopy⟩

example : CommGroup (RelHomotopySet (Fin 1) intervalPair) :=
  RelHomotopySet.commGroupOfSimplyConnected intervalPair 0

example : Cube.fullBoundaryClass (RelGenLoop.toSingularCube crossing)
    (RelGenLoop.mapsTo_toSingularCube crossing) = RelHomotopySet.mk crossing :=
  Cube.fullBoundaryClass_toSingularCube crossing
