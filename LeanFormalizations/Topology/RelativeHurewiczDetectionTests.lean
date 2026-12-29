module

import LeanFormalizations.Topology.RelativeHurewiczDetectionProof

open CategoryTheory Limits Set
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

local instance : ContractibleSpace I :=
  (contractible_iff_id_nullhomotopic I).mpr ⟨0, ⟨{
    toFun := fun r ↦ Icc.convexComb r.2 0 r.1
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ Icc.convexComb_zero _ _
    map_one_left := fun z ↦ Icc.convexComb_one _ _ }⟩⟩

private abbrev intervalPair : BasedTopPair :=
  ⟨TopPair.of (𝟙 (TopCat.of I)) Topology.IsEmbedding.id, (0 : I)⟩

local instance : SimplyConnectedSpace intervalPair.pair.snd := by
  change SimplyConnectedSpace I
  exact SimplyConnectedSpace.ofContractible I

local instance : SimplyConnectedSpace intervalPair.pair.fst := by
  change SimplyConnectedSpace I
  exact SimplyConnectedSpace.ofContractible I

private def tent (t : I) : I := Icc.convexComb t 0 t

private def motion : C(I × I^Fin 1, intervalPair.pair.fst) where
  toFun w := Icc.convexComb (tent (w.2 0)) 0 w.1
  continuous_toFun := by unfold tent; fun_prop

private def crossing : RelGenLoop (Fin 1) intervalPair :=
  RelGenLoop.mk motion (fun y ↦ ⟨motion (0, y), rfl⟩) (by
    rintro s y (rfl | ⟨j, hj⟩)
    · change Icc.convexComb (tent (y 0)) 0 (1 : I) = 0
      exact Icc.convexComb_one _ _
    · have hj' : j = 0 := Subsingleton.elim _ _
      subst j
      change Icc.convexComb (tent (y 0)) 0 s = 0
      rcases hj with h | h <;> simp [h, tent, Icc.convexComb_eq])

/-- The actual degree-two representative moves along its free face. -/
example : (RelGenLoop.toSingularCube crossing) (Fin.cons 0 (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)) ≠
    (RelGenLoop.toSingularCube crossing) (Fin.cons 0 (fun _ ↦ 0)) := by
  intro h
  simp only [crossing] at h
  have h := congrArg Subtype.val h
  change ((Icc.convexComb (tent ⟨1 / 2, by norm_num, by norm_num⟩) 0 0 : I) : ℝ) =
    ((Icc.convexComb (tent 0) 0 0 : I) : ℝ) at h
  norm_num [tent, Icc.coe_convexComb] at h

private theorem intervalPair_degree_one : Subsingleton (RelHomotopySet (Fin 0) intervalPair) := by
  have h₀ : Subsingleton (HomotopyGroup (Fin 0) intervalPair.pair.snd intervalPair.basepoint) :=
    HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  have h₁ : Subsingleton (HomotopyGroup (Option (Fin 0)) intervalPair.pair.fst
      (intervalPair.pair.map intervalPair.basepoint)) :=
    (homotopyGroupEquivFundamentalGroupOfUnique (Option (Fin 0))).subsingleton
  apply RelHomotopySet.subsingleton_of_injective_of_surjective
  · intro a b _
    exact h₀.elim a b
  · intro b
    exact ⟨default, h₁.elim _ b⟩

/-- The first-nonzero detector applies to the genuine degree-two representative. -/
example : RelHomotopySet.mk crossing = default := by
  let P := TopPair.toSSetPair.obj intervalPair.pair
  let R := AddCommGrpCat.of (ULift ℤ)
  have : IsIso P.hom := by
    change IsIso (TopCat.toSSet.map (𝟙 (TopCat.of I)))
    exact (TopCat.toSSet.map_id (TopCat.of I)).symm ▸ inferInstance
  have hC : IsZero (P.chainComplex R) := P.isZero_chainComplex R
  have hH : IsZero (P.homology R 2) :=
    (HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.down ℕ) 2).map_isZero hC
  have hLower (k : ℕ) (hk : k < 1) : Subsingleton (RelHomotopySet (Fin k) intervalPair) := by
    have hk₀ : k = 0 := by omega
    subst k
    exact intervalPair_degree_one
  let h := RelHomotopySet.subsingleton_of_isZero_relativeSingularHomology intervalPair 0 hLower hH
  exact h.elim _ _
