/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Adapted from Tau Ceti, Singular/Cubical/{Augment,Cone}.lean,
revision aa3cfad1274c06cff25f2b58848498b3c3f68d0f.
-/
module

public import LeanFormalizations.Topology.NormalizedCubicalChains
public import Mathlib.Topology.Homotopy.Contractible

/-!
# Contraction of normalized cubical chains

A homotopy from a constant to the identity gives a cone on each cube.
The boundary formula fills positive-degree cycles and degree-zero chains
with zero augmentation.
-/

@[expose] public section

noncomputable section

open unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace SingularCube

variable {v : X}

/-- Coning a cube along a contraction adds the time parameter as its first coordinate. -/
def cone (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) {n : ℕ}
    (c : SingularCube X n) : SingularCube X (n + 1) where
  toFun x := H (x 0, c (Fin.tail x))
  continuous_toFun := by fun_prop

@[simp]
theorem cone_apply (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) {n : ℕ}
    (c : SingularCube X n) (x : Fin (n + 1) → I) : cone H c x = H (x 0, c (Fin.tail x)) :=
  rfl

@[simp]
theorem face_zero_one_cone (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) {n : ℕ}
    (c : SingularCube X n) : face 0 1 (cone H c) = c := by
  ext x
  simp [Fin.insertNth_zero']

@[simp]
theorem face_zero_zero_cone (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X))
    {n : ℕ} (c : SingularCube X n) :
    face 0 0 (cone H c) = ContinuousMap.const _ v := by
  ext x
  simp [Fin.insertNth_zero']

@[simp]
theorem face_succ_cone (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) {n : ℕ}
    (j : Fin (n + 1)) (t : I) (c : SingularCube X (n + 1)) :
    face j.succ t (cone H c) = cone H (face j t c) := by
  ext x
  obtain ⟨a, y, rfl⟩ : ∃ a y, x = Fin.cons a y := ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
  simp

/-- Coning sends a degenerate cube to one that is degenerate in the same spatial coordinate. -/
theorem IsDegenerate.cone (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) {n : ℕ}
    {c : SingularCube X n} (h : IsDegenerate c) : IsDegenerate (SingularCube.cone H c) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i.succ, fun x t ↦ ?_⟩
  simp only [cone_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm,
    Fin.tail_update_succ, hi.apply_update]

end SingularCube

namespace NormalizedCubicalChain

variable (X) (R : Type*) [Ring R]

/-- The augmentation sends each zero cube to one. -/
def augment : NormalizedCubicalChain X R 0 →ₗ[R] R :=
  desc (fun _ ↦ 1) (fun c hc ↦ (SingularCube.not_isDegenerate_zero c hc).elim)

@[simp]
theorem augment_ofCube (c : SingularCube X 0) : augment X R (ofCube X R c) = 1 := by
  simp [augment]

variable {X}

theorem augment_map (f : C(X, Y)) (x : NormalizedCubicalChain X R 0) :
    augment Y R (map R f 0 x) = augment X R x := by
  have h : augment Y R ∘ₗ map R f 0 = augment X R :=
    linearMap_ext fun c ↦ by simp
  exact LinearMap.congr_fun h x

theorem augment_boundary (x : NormalizedCubicalChain X R 1) :
    augment X R (boundary X R 0 x) = 0 := by
  have h : augment X R ∘ₗ boundary X R 0 = 0 :=
    linearMap_ext fun c ↦ by simp
  exact LinearMap.congr_fun h x

variable {v : X}

/-- The cone operator on normalized chains, induced by the cone on singular cubes. -/
def cone (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) (n : ℕ) :
    NormalizedCubicalChain X R n →ₗ[R] NormalizedCubicalChain X R (n + 1) :=
  desc (fun c ↦ ofCube X R (c.cone H)) (fun _ hc ↦ ofCube_eq_zero R (hc.cone H))

@[simp]
theorem cone_ofCube (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) {n : ℕ}
    (c : SingularCube X n) :
    cone R H n (ofCube X R c) = ofCube X R (c.cone H) := by
  simp [cone]

theorem boundary_cone_add_cone_boundary
    (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X)) {n : ℕ}
    (x : NormalizedCubicalChain X R (n + 1)) :
    boundary X R (n + 1) (cone R H (n + 1) x) + cone R H n (boundary X R n x) = -x := by
  have h : boundary X R (n + 1) ∘ₗ cone R H (n + 1) + cone R H n ∘ₗ boundary X R n =
      -LinearMap.id := by
    refine linearMap_ext fun c ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
      cone_ofCube, boundary_ofCube, map_sum, map_smul, map_sub]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, SingularCube.face_zero_zero_cone,
      SingularCube.face_zero_one_cone, ofCube_eq_zero R (SingularCube.isDegenerate_const _),
      zero_sub, SingularCube.face_succ_cone, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib]
    abel
  exact LinearMap.congr_fun h x

theorem boundary_cone_zero (H : (ContinuousMap.const X v).Homotopy (ContinuousMap.id X))
    (x : NormalizedCubicalChain X R 0) :
    boundary X R 0 (cone R H 0 x) = augment X R x • ofCube X R (SingularCube.point v) - x := by
  have h : boundary X R 0 ∘ₗ cone R H 0 =
      LinearMap.toSpanSingleton R _ (ofCube X R (SingularCube.point v)) ∘ₗ augment X R -
        LinearMap.id := by
    refine linearMap_ext fun c ↦ ?_
    simp [SingularCube.point]
  exact LinearMap.congr_fun h x

/-- On a contractible space, a positive-dimensional cubical cycle is a boundary. -/
theorem exists_boundary_eq_of_boundary_eq_zero [ContractibleSpace X] {n : ℕ}
    {x : NormalizedCubicalChain X R (n + 1)} (hx : boundary X R n x = 0) :
    ∃ y, boundary X R (n + 1) y = x := by
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).1 ‹_›
  refine ⟨-cone R H.symm (n + 1) x, ?_⟩
  have h := boundary_cone_add_cone_boundary R H.symm x
  simp only [hx, map_zero, add_zero] at h
  simp [h]

/-- On a contractible space, a zero-chain with zero augmentation is a boundary. -/
theorem exists_boundary_eq_of_augment_eq_zero [ContractibleSpace X]
    {x : NormalizedCubicalChain X R 0} (hx : augment X R x = 0) :
    ∃ y, boundary X R 0 y = x := by
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).1 ‹_›
  exact ⟨-cone R H.symm 0 x, by simp [boundary_cone_zero R H.symm, hx]⟩

end NormalizedCubicalChain

end
