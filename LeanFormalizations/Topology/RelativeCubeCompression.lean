/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.RelativeCubeBoundaryPair
public import LeanFormalizations.Topology.CubeBoundaryExtension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Normalization and compression of relative cubes

First contract the union of the top and side faces within the full boundary.
Then move its constant value along a path to the chosen basepoint. Extend the
motion across the free face in the subspace, and extend the resulting full
boundary motion over the original cube in the ambient space.

The two extensions and the open-box contraction are adapted from the Tau Ceti
contributors' [disk normalization](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Homotopy/Relative/Disk.lean)
and [open-box contraction](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Topology/Homotopy/Cube/Radius.lean).
-/

public section

open CategoryTheory Set
open scoped Topology unitInterval

universe u

namespace Cube

variable {n : ℕ}

private def split (n : ℕ) : (I^(Fin (n + 1))) ≃ₜ I × I^(Fin n) :=
  Homeomorph.ulift.{0}.symm.trans (splitFirst.{0} n)

private theorem split_apply (x : I^(Fin (n + 1))) : split n x = (x 0, Fin.tail x) := rfl

/-- The top and side faces of the cube in product coordinates. -/
private def openBox (n : ℕ) : Set (I × I^(Fin n)) :=
  {x | x.1 = 1 ∨ x.2 ∈ boundary (Fin n)}

/-- The full cubical boundary in product coordinates. -/
private def productBoundary (n : ℕ) : Set (I × I^(Fin n)) :=
  {x | x.1 = 0} ∪ openBox n

private theorem split_mem_productBoundary (x : I^(Fin (n + 1))) :
    split n x ∈ productBoundary n ↔ x ∈ boundary (Fin (n + 1)) := by
  rw [split_apply]
  change (x 0 = 0 ∨ (x 0 = 1 ∨ Fin.tail x ∈ boundary (Fin n))) ↔ _
  constructor
  · rintro (h | h | ⟨i, hi⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨i.succ, hi⟩
  · rintro ⟨i, hi⟩
    refine Fin.cases ?_ (fun j hj => Or.inr (Or.inr ⟨j, hj⟩)) i hi
    rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private theorem split_symm_mem_boundary (x : I × I^(Fin n)) :
    (split n).symm x ∈ boundary (Fin (n + 1)) ↔ x ∈ productBoundary n := by
  rw [← split_mem_productBoundary, (split n).apply_symm_apply]

private noncomputable def boxCenter (n : ℕ) : openBox n :=
  ⟨(1, fun _ => ⟨1 / 2, by norm_num, by norm_num⟩), Or.inl rfl⟩

/-- Push the sides up to the top face, and then contract that face to its centre. -/
private noncomputable def contractBox (t : I) (x : I × I^(Fin n)) : I × I^(Fin n) :=
  (projIcc 0 1 zero_le_one ((x.1 : ℝ) + 2 * t),
    fun i => projIcc 0 1 zero_le_one (1 / 2 + ((x.2 i : ℝ) - 1 / 2) * min 1 (2 - 2 * (t : ℝ))))

private theorem continuous_contractBox :
    Continuous fun p : I × (I × I^(Fin n)) => contractBox p.1 p.2 := by
  refine (continuous_projIcc.comp ?_).prodMk (continuous_pi fun i => continuous_projIcc.comp ?_)
  · fun_prop
  · fun_prop

private theorem contractBox_zero (x : I × I^(Fin n)) : contractBox 0 x = x := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change projIcc 0 1 zero_le_one ((x.1 : ℝ) + 2 * ((0 : I) : ℝ)) = x.1
    simp
  · change projIcc 0 1 zero_le_one
      (1 / 2 + ((x.2 i : ℝ) - 1 / 2) * min 1 (2 - 2 * ((0 : I) : ℝ))) = x.2 i
    have h : (1 : ℝ) / 2 + ((x.2 i : ℝ) - 1 / 2) * min 1 (2 - 2 * ((0 : I) : ℝ)) =
        x.2 i := by norm_num
    rw [h]
    exact projIcc_val _ _

private theorem contractBox_one (x : I × I^(Fin n)) : contractBox 1 x = (boxCenter n).val := by
  refine Prod.ext ?_ (funext fun i => Subtype.ext ?_)
  · change projIcc 0 1 zero_le_one ((x.1 : ℝ) + 2 * ((1 : I) : ℝ)) = 1
    rw [projIcc_eq_one]
    norm_num
    linarith [x.1.2.1]
  · change (projIcc 0 1 zero_le_one
      (1 / 2 + ((x.2 i : ℝ) - 1 / 2) * min 1 (2 - 2 * ((1 : I) : ℝ))) : ℝ) = 1 / 2
    norm_num [coe_projIcc]

private theorem contractBox_mem (t : I) {x : I × I^(Fin n)} (hx : x ∈ openBox n) :
    contractBox t x ∈ openBox n := by
  have ht₀ := t.2.1
  change (contractBox t x).1 = 1 ∨ (contractBox t x).2 ∈ boundary (Fin n)
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rcases hx with hx | hx
    · left
      change projIcc 0 1 zero_le_one ((x.1 : ℝ) + 2 * t) = 1
      rw [projIcc_eq_one, hx]
      norm_num
      linarith
    · right
      have heq : (contractBox t x).2 = x.2 := by
        funext i
        change projIcc 0 1 zero_le_one _ = x.2 i
        have h : (1 : ℝ) / 2 + ((x.2 i : ℝ) - 1 / 2) * min 1 (2 - 2 * (t : ℝ)) = x.2 i := by
          rw [min_eq_left (by linarith)]
          ring
        rw [h]
        exact projIcc_val _ _
      exact heq.symm ▸ hx
  · left
    change projIcc 0 1 zero_le_one ((x.1 : ℝ) + 2 * t) = 1
    rw [projIcc_eq_one]
    linarith [x.1.2.1]

private theorem isClosed_openBox : IsClosed (openBox n) :=
  (isClosed_eq continuous_fst continuous_const).union
    (isClosed_fullBoundary.preimage continuous_snd)

variable {X : BasedTopPair.{u}}

/-- Lift the prescribed motion of the top and sides across the free face, within the
actual subspace of the pair. -/
private theorem exists_productBoundary_homotopy
    (g : C(I × I^(Fin n), X.pair.fst))
    (hg : MapsTo g (productBoundary n) (range X.pair.map))
    (B : C(I × ↥(openBox n), X.pair.snd))
    (hB : ∀ x : openBox n, X.pair.map (B (0, x)) = g x.val) :
    ∃ H : C(I × ↥(productBoundary n), X.pair.snd),
      (∀ x : productBoundary n, X.pair.map (H (0, x)) = g x.val) ∧
      (∀ t (x : openBox n), H (t, ⟨x.val, Or.inr x.property⟩) = B (t, x)) := by
  classical
  let g₀ : C(I^(Fin n), X.pair.fst) :=
    g.comp ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩
  have hg₀ (x : I^(Fin n)) : g₀ x ∈ range X.pair.map := hg (Or.inl rfl)
  let c₀ := X.pair.liftContinuousMap g₀ hg₀
  let j (x : boundary (Fin n)) : openBox n := ⟨(0, x.val), Or.inr x.property⟩
  have hj : Continuous j :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  let bottomMotion : C(I × ↥(boundary (Fin n)), X.pair.snd) :=
    B.comp ⟨fun p => (p.1, j p.2), continuous_fst.prodMk (hj.comp continuous_snd)⟩
  have hcompat (x : boundary (Fin n)) : bottomMotion (0, x) = c₀ x := by
    apply X.pair.isEmbedding_map.injective
    exact (hB (j x)).trans (X.pair.map_liftContinuousMap_apply g₀ hg₀ x).symm
  obtain ⟨K, hK₀, hK⟩ := exists_boundary_homotopy_extension c₀ bottomMotion hcompat
  let S : Set (I × (I × I^(Fin n))) := {p | p.2.1 = 0}
  let T : Set (I × (I × I^(Fin n))) := Prod.snd ⁻¹' openBox n
  let glue (p : I × (I × I^(Fin n))) : X.pair.snd :=
    if hp : p.2 ∈ openBox n then B (p.1, ⟨p.2, hp⟩) else K (p.1, p.2.2)
  have hS : ContinuousOn glue S := by
    apply (K.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn.congr
    rintro ⟨t, s, x⟩ hs
    change s = 0 at hs
    subst s
    by_cases hx : (0, x) ∈ openBox n
    · rw [show glue (t, 0, x) = B (t, ⟨(0, x), hx⟩) from dite_eq_left hx]
      have hbd : x ∈ boundary (Fin n) := hx.resolve_left (by simp)
      exact (hK t ⟨x, hbd⟩).symm
    · exact dite_eq_right hx
  have hT : ContinuousOn glue T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : T.domRestrict glue = fun p : T => B (p.val.1, ⟨p.val.2, p.property⟩) := by
      funext p
      exact dite_eq_left p.property
    rw [heq]
    exact B.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hglue : ContinuousOn glue (S ∪ T) :=
    hS.union_of_isClosed hT (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
      (isClosed_openBox.preimage continuous_snd)
  refine ⟨⟨fun p => glue (p.1, p.2.val), hglue.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun p => p.2.property⟩, ?_, ?_⟩
  · intro x
    change X.pair.map (glue (0, x.val)) = g x.val
    by_cases hx : x.val ∈ openBox n
    · rw [show glue (0, x.val) = B (0, ⟨x.val, hx⟩) from dite_eq_left hx]
      exact hB _
    · have hx₀ : x.val.1 = 0 := x.property.resolve_right hx
      rw [show glue (0, x.val) = K (0, x.val.2) from dite_eq_right hx, hK₀]
      exact (X.pair.map_liftContinuousMap_apply g₀ hg₀ x.val.2).trans
        (congrArg g (Prod.ext hx₀.symm rfl))
  · intro t x
    exact dite_eq_left x.property

private theorem exists_openBox_homotopy [PathConnectedSpace X.pair.snd]
    (g : C(I × I^(Fin n), X.pair.fst))
    (hg : MapsTo g (productBoundary n) (range X.pair.map)) :
    ∃ B : C(I × ↥(openBox n), X.pair.snd),
      (∀ x : openBox n, X.pair.map (B (0, x)) = g x.val) ∧
      (∀ x : openBox n, B (1, x) = X.basepoint) := by
  let gJ : C(↥(openBox n), X.pair.fst) := g.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hgJ (x : openBox n) : gJ x ∈ range X.pair.map := hg (Or.inr x.property)
  let j := X.pair.liftContinuousMap gJ hgJ
  let b := j (boxCenter n)
  let H : j.Homotopy (ContinuousMap.const _ b) :=
    { toFun := fun p => j ⟨contractBox p.1 p.2.val, contractBox_mem p.1 p.2.property⟩
      continuous_toFun := j.continuous.comp ((continuous_contractBox.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun x => congrArg j (Subtype.ext (contractBox_zero x.val))
      map_one_left := fun x => congrArg j (Subtype.ext (contractBox_one x.val)) }
  obtain ⟨γ⟩ := PathConnectedSpace.joined b X.basepoint
  let G : (ContinuousMap.const (↥(openBox n)) b).Homotopy
      (ContinuousMap.const _ X.basepoint) :=
    { toFun := fun p => γ p.1
      continuous_toFun := γ.continuous.comp continuous_fst
      map_zero_left := fun _ => γ.source
      map_one_left := fun _ => γ.target }
  let B := H.trans G
  exact ⟨B.toContinuousMap, fun x => (congrArg X.pair.map (B.apply_zero x)).trans
    (X.pair.map_liftContinuousMap_apply _ _ _), B.apply_one⟩

/-- Normalize a full-boundary cube by a homotopy whose boundary stays in the actual
embedded subspace. The representative has the specified basepoint. -/
private theorem exists_homotopicWith_relGenLoop [PathConnectedSpace X.pair.snd]
    (c : C(I^(Fin (n + 1)), X.pair.fst))
    (hc : MapsTo c (boundary (Fin (n + 1))) (range X.pair.map)) :
    ∃ p : RelGenLoop (Fin n) X,
      c.HomotopicWith (p.val.comp ⟨split n, (split n).continuous⟩)
        (fun g => MapsTo g (boundary (Fin (n + 1))) (range X.pair.map)) := by
  let e := split n
  let g := c.comp ⟨e.symm, e.symm.continuous⟩
  have hg : MapsTo g (productBoundary n) (range X.pair.map) :=
    fun _ hz => hc ((split_symm_mem_boundary _).2 hz)
  obtain ⟨B, hB₀, hB₁⟩ := exists_openBox_homotopy g hg
  obtain ⟨K, hK₀, hK⟩ := exists_productBoundary_homotopy g hg B hB₀
  let j (z : boundary (Fin (n + 1))) : productBoundary n :=
    ⟨e z.val, (split_mem_productBoundary _).2 z.property⟩
  have hj : Continuous j := (e.continuous.comp continuous_subtype_val).subtype_mk _
  let D : C(I × ↥(boundary (Fin (n + 1))), X.pair.fst) :=
    X.pair.map.hom.comp (K.comp ⟨fun p => (p.1, j p.2), continuous_fst.prodMk
      (hj.comp continuous_snd)⟩)
  have hD₀ (z : boundary (Fin (n + 1))) : D (0, z) = c z.val :=
    (hK₀ (j z)).trans (congrArg c (e.symm_apply_apply _))
  obtain ⟨H, hH₀, hH⟩ := exists_boundary_homotopy_extension c D hD₀
  have hHmem (t : I) {z : I^(Fin (n + 1))} (hz : z ∈ boundary (Fin (n + 1))) :
      H (t, z) ∈ range X.pair.map :=
    ⟨K (t, j ⟨z, hz⟩), (hH t ⟨z, hz⟩).symm⟩
  let f := (H.curry 1).comp ⟨e.symm, e.symm.continuous⟩
  have hf (x : I^(Fin n)) : f (0, x) ∈ range X.pair.map :=
    hHmem 1 ((split_symm_mem_boundary _).2 (Or.inl rfl))
  have hbase (s : I) (x : I^(Fin n)) (hx : (s, x) ∈ openBox n) :
      f (s, x) = X.pair.map X.basepoint := by
    let z : boundary (Fin (n + 1)) := ⟨e.symm (s, x), (split_symm_mem_boundary _).2 (Or.inr hx)⟩
    have he : j z = ⟨(s, x), Or.inr hx⟩ := Subtype.ext (e.apply_symm_apply _)
    change H (1, z.val) = _
    rw [hH 1 z]
    change X.pair.map (K (1, j z)) = _
    rw [he, hK 1 ⟨(s, x), hx⟩, hB₁]
  let p : RelGenLoop (Fin n) X := RelGenLoop.mk f hf hbase
  refine ⟨p, ⟨{
    toContinuousMap := H
    map_zero_left := hH₀
    map_one_left := ?_
    prop' := fun t _ hz => hHmem t hz }⟩⟩
  intro z
  change H (1, z) = H (1, e.symm (e z))
  rw [e.symm_apply_apply]

/-- An actual map of pairs out of the full-boundary cube is homotopic as a map of
pairs to the original cube-pair map of a based relative representative. -/
theorem exists_homotopic_relGenLoop [PathConnectedSpace X.pair.snd]
    (f : boundaryPair.{u} (n + 1) ⟶ X.pair) :
    ∃ p : RelGenLoop (Fin n) X, TopPair.Homotopic f (RelGenLoop.toCubeBoundaryPairHom p) := by
  let c : C(I^(Fin (n + 1)), X.pair.fst) :=
    (TopPair.Hom.fst f).hom.comp ⟨ULift.up, continuous_uliftUp⟩
  have hc : MapsTo c (boundary (Fin (n + 1))) (range X.pair.map) := fun z hz =>
    ⟨TopPair.Hom.snd f ⟨⟨z⟩, hz⟩, TopPair.Hom.w_apply f ⟨⟨z⟩, hz⟩⟩
  obtain ⟨p, ⟨H⟩⟩ := exists_homotopicWith_relGenLoop c hc
  let B : C(I × (boundaryPair.{u} (n + 1)).snd, X.pair.fst) :=
    ⟨fun z => H (z.1, z.2.val.down), H.continuous.comp
      (continuous_fst.prodMk (continuous_uliftDown.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have hB (z : I × (boundaryPair.{u} (n + 1)).snd) : B z ∈ range X.pair.map :=
    H.prop z.1 z.2.property
  refine ⟨p, ⟨{
    fst := H.toHomotopy.compContinuousMap ⟨ULift.down, continuous_uliftDown⟩
    snd := { toContinuousMap := X.pair.liftContinuousMap B hB
             map_zero_left := fun z => X.pair.isEmbedding_map.injective ?_
             map_one_left := fun z => X.pair.isEmbedding_map.injective ?_ }
    w := ?_ }⟩⟩
  · rw [ContinuousMap.toFun_eq_coe, TopPair.map_liftContinuousMap_apply, TopPair.Hom.w_apply]
    exact H.apply_zero _
  · rw [ContinuousMap.toFun_eq_coe, TopPair.map_liftContinuousMap_apply, TopPair.Hom.w_apply]
    exact H.apply_one _
  · ext z
    exact (X.pair.map_liftContinuousMap_apply B hB (TopCat.I.homeomorph z.2, z.1)).symm

/-- Triviality of the based relative homotopy set in degree `n + 1` compresses every
full-boundary cube in that degree into the subspace, fixing its original boundary. -/
theorem exists_homotopicRel_range_subset_of_subsingleton [PathConnectedSpace X.pair.snd]
    (h : Subsingleton (RelHomotopySet (Fin n) X))
    (c : C(I^(Fin (n + 1)), X.pair.fst))
    (hc : MapsTo c (boundary (Fin (n + 1))) (range X.pair.map)) :
    ∃ c' : C(I^(Fin (n + 1)), X.pair.fst),
      range c' ⊆ range X.pair.map ∧ c.HomotopicRel c' (boundary (Fin (n + 1))) := by
  obtain ⟨p, ⟨H⟩⟩ := exists_homotopicWith_relGenLoop c hc
  let q : RelGenLoop (Fin n) X := RelGenLoop.const
  obtain ⟨F⟩ := RelHomotopySet.mk_eq_mk.mp (h.elim (RelHomotopySet.mk p) (RelHomotopySet.mk q))
  let e : C(I^(Fin (n + 1)), I × I^(Fin n)) := ⟨split n, (split n).continuous⟩
  let G := H.trans
    { toHomotopy := F.toHomotopy.compContinuousMap e
      prop' := fun t z hz => RelGenLoop.apply_mem_range_of_mem_fullBoundary ⟨_, F.prop t⟩ hz }
  have hG₁ (z : I^(Fin (n + 1))) : G (1, z) ∈ range X.pair.map :=
    ⟨X.basepoint, ((G.apply_one z).trans (RelGenLoop.const_apply (X := X) (e z))).symm⟩
  obtain ⟨c', hc', hfix⟩ := exists_boundary_fixed_compression G.toContinuousMap hG₁
    (fun t z => G.prop t z.property)
  have h₀ : G.toContinuousMap.curry 0 = c := ContinuousMap.ext fun z => G.apply_zero z
  exact ⟨c', hc', h₀ ▸ hfix⟩

/-- Component surjectivity and lower relative homotopy vanishing give full-boundary-fixed
compression in every degree below `d`, including the zero-cube. -/
theorem exists_homotopicRel_range_subset_below [PathConnectedSpace X.pair.snd]
    {d : ℕ} (h₀ : ∀ x : X.pair.fst, ∃ a : X.pair.snd, Joined (X.pair.map a) x)
    (h : ∀ k : ℕ, k + 1 < d → Subsingleton (RelHomotopySet (Fin k) X))
    {m : ℕ} (hm : m < d) (c : C(I^(Fin m), X.pair.fst))
    (hc : MapsTo c (boundary (Fin m)) (range X.pair.map)) :
    ∃ c' : C(I^(Fin m), X.pair.fst),
      range c' ⊆ range X.pair.map ∧ c.HomotopicRel c' (boundary (Fin m)) := by
  cases m with
  | zero =>
    obtain ⟨a, ⟨γ⟩⟩ := h₀ (c default)
    let δ := γ.symm
    refine ⟨ContinuousMap.const _ (X.pair.map a), ?_, ⟨{
      toFun := fun p => δ p.1
      continuous_toFun := δ.continuous.comp continuous_fst
      map_zero_left := fun z => δ.source.trans (congrArg c (Subsingleton.elim _ z))
      map_one_left := fun _ => δ.target
      prop' := fun _ _ hz => ?_ }⟩⟩
    · rintro _ ⟨_, rfl⟩
      exact mem_range_self _
    · obtain ⟨i, _⟩ := hz
      exact i.elim0
  | succ k =>
    exact exists_homotopicRel_range_subset_of_subsingleton (h k hm) c hc

end Cube
