/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.RelativeCubePairClass

/-!
# Orientation of actual based relative classes

Reflection of a nondistinguished coordinate inverts the class by the based
group law. The square sweep homotopy moves this calculation to the first
coordinate. The geometric move is adapted from the Tau Ceti contributors'
[square sweep](https://github.com/TauCetiProject/TauCeti/blob/f5dcd9f0769ee52f239c814bed2c5e5ada20dfb5/TauCeti/Topology/Homotopy/Cube/SquareSweep.lean).
-/

public section

noncomputable section

open Set
open scoped Topology unitInterval

universe u

namespace Cube

private def reflectAt {m : ℕ} (i : Fin m) : C(I^Fin m, I^Fin m) where
  toFun z := Function.update z i (σ (z i))
  continuous_toFun := by fun_prop

private theorem mapsTo_reflectAt {m : ℕ} (i : Fin m) :
    MapsTo (reflectAt i) (Cube.boundary (Fin m)) (Cube.boundary (Fin m)) := by
  rintro z ⟨k, hk⟩
  refine ⟨k, ?_⟩
  change Function.update z i (σ (z i)) k = 0 ∨ Function.update z i (σ (z i)) k = 1
  rcases eq_or_ne k i with rfl | hki
  · rw [Function.update_self]
    rcases hk with hk | hk
    · exact Or.inr (by simp [hk])
    · exact Or.inl (by simp [hk])
  · rwa [Function.update_of_ne hki]

private def reflectionSquare : C(I × I, I × I) :=
  (.prodMap ⟨σ, unitInterval.continuous_symm⟩ (.id I))

private theorem cubeOnSquare_reflectionSquare {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    cubeOnSquare i j reflectionSquare = reflectAt i := by
  apply ContinuousMap.ext
  intro z
  funext k
  change cubeOnSquare i j reflectionSquare z k = Function.update z i (σ (z i)) k
  rcases eq_or_ne k i with rfl | hki
  · rw [cubeOnSquare_apply_left hij, Function.update_self]
    rfl
  rcases eq_or_ne k j with rfl | hkj
  · rw [cubeOnSquare_apply_right, Function.update_of_ne hki]
    rfl
  · rw [cubeOnSquare_apply_of_ne hki hkj, Function.update_of_ne hki]

private theorem cubeOnSquare_prodSwap_comm {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    cubeOnSquare i j .prodSwap = cubeOnSquare j i .prodSwap := by
  ext z k
  rcases eq_or_ne k i with rfl | hki
  · rw [cubeOnSquare_apply_left hij, cubeOnSquare_apply_right]
    rfl
  rcases eq_or_ne k j with rfl | hkj
  · rw [cubeOnSquare_apply_right, cubeOnSquare_apply_left hij.symm]
    rfl
  · rw [cubeOnSquare_apply_of_ne hki hkj, cubeOnSquare_apply_of_ne hkj hki]

private theorem homotopicWith_comp_cubeOnSquare {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    {m : ℕ} {g : C(I^Fin m, Y)} (hg : MapsTo g (Cube.boundary (Fin m)) B) {i j : Fin m} (hij : i ≠ j)
    {S T : C(I × I, I × I)} (h : S.HomotopicWith T fun f ↦ MapsTo f squareBoundary squareBoundary) :
    (g.comp (cubeOnSquare i j S)).HomotopicWith (g.comp (cubeOnSquare i j T)) fun f ↦
      MapsTo f (Cube.boundary (Fin m)) B := by
  obtain ⟨F⟩ := h
  refine ⟨{
    toFun := fun r ↦ g (Function.update
      (Function.update r.2 i (F (r.1, (r.2 i, r.2 j))).1) j (F (r.1, (r.2 i, r.2 j))).2)
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ by simp [cubeOnSquare_apply]
    map_one_left := fun z ↦ by simp [cubeOnSquare_apply]
    prop' := fun t _ hx ↦ hg (by
      have h' := mapsTo_cubeOnSquare hij (F.prop t) hx
      have hf' (w) : F.curry t w = F (t, w) := ContinuousMap.Homotopy.curry_apply F.toHomotopy t w
      simpa only [cubeOnSquare_apply, hf'] using h') }⟩

private theorem reflectAt_homotopicWith_reflectAt {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    {m : ℕ} {g : C(I^Fin m, Y)} (hg : MapsTo g (Cube.boundary (Fin m)) B) {i j : Fin m} (hij : i ≠ j) :
    (g.comp (reflectAt i)).HomotopicWith (g.comp (reflectAt j)) fun f ↦
      MapsTo f (Cube.boundary (Fin m)) B := by
  have hi := homotopicWith_comp_cubeOnSquare hg hij squareSweep_homotopicWith_prodMap_symm
  have hj := homotopicWith_comp_cubeOnSquare hg hij.symm squareSweep_homotopicWith_prodMap_symm
  change (g.comp (cubeOnSquare i j squareSweep)).HomotopicWith
    (g.comp (cubeOnSquare i j reflectionSquare)) _ at hi
  change (g.comp (cubeOnSquare j i squareSweep)).HomotopicWith
    (g.comp (cubeOnSquare j i reflectionSquare)) _ at hj
  rw [cubeOnSquare_reflectionSquare hij] at hi
  rw [cubeOnSquare_reflectionSquare hij.symm] at hj
  have h₁ := homotopicWith_comp_cubeOnSquare hg hij squareSweep_homotopicWith_prodSwap
  have h₂ := homotopicWith_comp_cubeOnSquare hg hij.symm squareSweep_homotopicWith_prodSwap
  rw [← cubeOnSquare_prodSwap_comm hij] at h₂
  exact hi.symm.trans (h₁.trans (h₂.symm.trans hj))

variable {X : BasedTopPair.{u}} {n : ℕ} [SimplyConnectedSpace X.pair.snd]

private theorem split_reflectAt_succ (i : Fin (n + 1)) (z : I^Fin (n + 2)) :
    Cube.split (n + 1) (reflectAt i.succ z) =
      (z 0, Function.update (Fin.tail z) i (σ (z i.succ))) := by
  rw [Cube.split_apply]
  apply Prod.ext
  · change Function.update z i.succ (σ (z i.succ)) 0 = z 0
    rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · funext j
    rcases eq_or_ne j i with rfl | hji
    · simp [reflectAt, Fin.tail]
    · change Function.update z i.succ (σ (z i.succ)) j.succ = _
      rw [Function.update_of_ne (fun h ↦ hji (Fin.succ_injective _ h))]
      change z j.succ = Function.update (Fin.tail z) i (σ (z i.succ)) j
      rw [Function.update_of_ne hji]
      rfl

omit [SimplyConnectedSpace X.pair.snd] in
private theorem relGenLoop_toSingularCube_reflectAt_succ (i : Fin (n + 1))
    (p : RelGenLoop (Fin (n + 1)) X) :
    (RelGenLoop.toSingularCube p).comp (reflectAt i.succ) = RelGenLoop.toSingularCube (RelGenLoop.symmAt i p) := by
  ext z
  rw [ContinuousMap.comp_apply, RelGenLoop.toSingularCube_apply, RelGenLoop.toSingularCube_apply]
  have h := split_reflectAt_succ i z
  rw [Cube.split_apply] at h
  rw [h, RelGenLoop.symmAt_apply]
  apply congrArg (fun w ↦ p w)
  refine Prod.ext rfl ?_
  funext j
  change Function.update (Fin.tail z) i (σ (z i.succ)) j =
    if j = i then σ (Fin.tail z i) else Fin.tail z j
  by_cases h : j = i
  · subst j
    simp [Fin.tail]
  · simp [h, Function.update_of_ne]

private theorem fullBoundaryClass_reflectAt_succ {c : C(I^Fin (n + 2), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range X.pair.map)) (i : Fin (n + 1)) :
    fullBoundaryClass (c.comp (reflectAt i.succ)) (hc.comp (mapsTo_reflectAt i.succ)) =
      (fullBoundaryClass c hc)⁻¹ := by
  obtain ⟨p, ⟨H⟩⟩ := Cube.exists_homotopicWith_relGenLoop c hc
  have hEq : p.val.comp ⟨Cube.split (n + 1), (Cube.split (n + 1)).continuous⟩ = RelGenLoop.toSingularCube p := by
    apply ContinuousMap.ext
    intro z
    rw [RelGenLoop.toSingularCube_apply, ContinuousMap.comp_apply]
    change p.val (Cube.split (n + 1) z) = _
    rw [Cube.split_apply]
    rfl
  have hH : c.HomotopyWith (RelGenLoop.toSingularCube p)
      (fun f ↦ MapsTo f (Cube.boundary (Fin (n + 2))) (range X.pair.map)) := hEq ▸ H
  have h := fullBoundaryClass_eq_mk hc ⟨hH⟩
  rw [h, RelHomotopySet.inv_spec i]
  apply fullBoundaryClass_eq_mk
  rw [← relGenLoop_toSingularCube_reflectAt_succ]
  exact ⟨{
    toHomotopy := hH.toHomotopy.compContinuousMap (reflectAt i.succ)
    prop' := fun t ↦ (hH.prop t).comp (mapsTo_reflectAt i.succ) }⟩

private theorem fullBoundaryClass_reflectAt {c : C(I^Fin (n + 2), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range X.pair.map)) (i : Fin (n + 2)) :
    fullBoundaryClass (c.comp (reflectAt i)) (hc.comp (mapsTo_reflectAt i)) =
      (fullBoundaryClass c hc)⁻¹ := by
  induction i using Fin.cases with
  | zero =>
    let j : Fin (n + 1) := 0
    exact (fullBoundaryClass_congr _ _ (reflectAt_homotopicWith_reflectAt hc (Fin.succ_ne_zero j).symm)).trans
      (fullBoundaryClass_reflectAt_succ hc j)
  | succ i => exact fullBoundaryClass_reflectAt_succ hc i

/-- Sweeping a square of two distinct coordinates inverts the actual based relative class. -/
theorem fullBoundaryClass_cubeOnSquare_squareSweep {c : C(I^Fin (n + 2), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range X.pair.map))
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    fullBoundaryClass (c.comp (cubeOnSquare i j squareSweep)) (hc.comp (mapsTo_cubeOnSquare hij mapsTo_squareSweep)) =
      (fullBoundaryClass c hc)⁻¹ := by
  have h := homotopicWith_comp_cubeOnSquare hc hij squareSweep_homotopicWith_prodMap_symm
  change (c.comp (cubeOnSquare i j squareSweep)).HomotopicWith
    (c.comp (cubeOnSquare i j reflectionSquare)) _ at h
  rw [cubeOnSquare_reflectionSquare hij] at h
  exact (fullBoundaryClass_congr _ _ h).trans (fullBoundaryClass_reflectAt hc i)

/-- Exchanging two coordinates preserves the full cubical boundary. -/
theorem mapsTo_cubeOnSquare_prodSwap {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    MapsTo (cubeOnSquare i j .prodSwap) (Cube.boundary (Fin m)) (Cube.boundary (Fin m)) := by
  obtain ⟨H⟩ := squareSweep_homotopicWith_prodSwap
  exact mapsTo_cubeOnSquare hij (by simpa using H.prop 1)

/-- Exchanging two coordinates inverts the actual based relative class. -/
theorem fullBoundaryClass_cubeOnSquare_prodSwap {c : C(I^Fin (n + 2), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range X.pair.map))
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    fullBoundaryClass (c.comp (cubeOnSquare i j .prodSwap)) (hc.comp (mapsTo_cubeOnSquare_prodSwap hij)) =
      (fullBoundaryClass c hc)⁻¹ :=
  (fullBoundaryClass_congr _ _ (homotopicWith_comp_cubeOnSquare hc hij squareSweep_homotopicWith_prodSwap)).symm.trans
    (fullBoundaryClass_cubeOnSquare_squareSweep hc hij)

end Cube
