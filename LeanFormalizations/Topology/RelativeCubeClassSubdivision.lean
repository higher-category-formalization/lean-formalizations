/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.RelativeCubePairClass
public import LeanFormalizations.Topology.RelativeCubeClassOrientation

/-!
# Subdividing a cube whose dividing wall maps into the subspace

The two half-cubes are normalized simultaneously. Their horns are contracted
toward the same point of the common wall and then moved along one shared path
to the chosen basepoint. This is adapted from the Tau Ceti contributors'
[proof of concatenation of classes](https://github.com/TauCetiProject/TauCeti/blob/f5dcd9f0769ee52f239c814bed2c5e5ada20dfb5/TauCeti/AlgebraicTopology/Homotopy/Relative/Pair/Class.lean).
-/

public section

noncomputable section

open Set
open scoped Topology unitInterval

universe u

namespace Cube

private def contractBoxToward {m : ℕ} (z₀ : I^Fin m) (u : I) (w : I × I^Fin m) : I × I^Fin m :=
  (projIcc 0 1 zero_le_one ((w.1 : ℝ) + 2 * u),
    fun i ↦ Icc.convexComb (w.2 i) (z₀ i) (projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)))

private theorem continuous_contractBoxToward {m : ℕ} (z₀ : I^Fin m) :
    Continuous fun r : I × (I × I^Fin m) ↦ contractBoxToward z₀ r.1 r.2 := by
  unfold contractBoxToward
  fun_prop

private theorem contractBoxToward_zero {m : ℕ} (z₀ : I^Fin m) (w : I × I^Fin m) :
    contractBoxToward z₀ 0 w = w := by
  apply Prod.ext
  · simp [contractBoxToward]
  · funext i
    simp [contractBoxToward, projIcc_of_le_left]

private theorem contractBoxToward_one {m : ℕ} (z₀ : I^Fin m) (w : I × I^Fin m) :
    contractBoxToward z₀ 1 w = (1, z₀) := by
  apply Prod.ext
  · change projIcc 0 1 zero_le_one ((w.1 : ℝ) + 2 * ((1 : I) : ℝ)) = 1
    rw [projIcc_eq_one]
    norm_num
    linarith [w.1.property.1]
  · funext i
    norm_num [contractBoxToward]

private theorem contractBoxToward_mem {m : ℕ} (z₀ : I^Fin m) (u : I) {w : I × I^Fin m}
    (hw : w ∈ Cube.openBox m) : contractBoxToward z₀ u w ∈ Cube.openBox m := by
  change (contractBoxToward z₀ u w).1 = 1 ∨ (contractBoxToward z₀ u w).2 ∈ Cube.boundary (Fin m)
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · rcases hw with hw | hw
    · left
      change projIcc 0 1 zero_le_one ((w.1 : ℝ) + 2 * u) = 1
      rw [projIcc_eq_one, hw]
      norm_num
      linarith [u.property.1]
    · right
      have h : projIcc (0 : ℝ) 1 zero_le_one (2 * (u : ℝ) - 1) = 0 :=
        projIcc_eq_zero.2 (by linarith)
      simpa only [contractBoxToward, h, Icc.convexComb_zero] using hw
  · left
    change projIcc 0 1 zero_le_one ((w.1 : ℝ) + 2 * u) = 1
    rw [projIcc_eq_one]
    linarith [w.1.property.1]

private theorem contractBoxToward_update {m : ℕ} (z₀ z : I^Fin m) (i : Fin m) (u s e : I) :
    contractBoxToward (Function.update z₀ i e) u (s, Function.update z i e) =
      ((contractBoxToward z₀ u (s, z)).1, Function.update (contractBoxToward z₀ u (s, z)).2 i e) := by
  refine Prod.ext rfl ?_
  funext j
  rcases eq_or_ne j i with rfl | hji
  · simp [contractBoxToward, Icc.convexComb_eq]
  · simp [contractBoxToward, hji]

/-- Glue two continuously parametrized cubes along agreeing faces and reparametrize each half. -/
private def concatenateAt {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {m : ℕ}
    (i : Fin m) (f g : C(Z × I^Fin m, Y))
    (h : ∀ s t, f (s, Function.update t i 1) = g (s, Function.update t i 0)) : C(Z × I^Fin m, Y) where
  toFun w := if (w.2 i : ℝ) ≤ 1 / 2
    then f (w.1, Function.update w.2 i (projIcc 0 1 zero_le_one (2 * w.2 i)))
    else g (w.1, Function.update w.2 i (projIcc 0 1 zero_le_one (2 * w.2 i - 1)))
  continuous_toFun := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const fun w hw ↦ ?_
    rw [hw]
    convert h w.1 w.2 using 4 <;> ext <;> norm_num

private theorem update_mem_productBoundary {m : ℕ} {w : I × I^Fin m} {i : Fin m} {e : I}
    (hw : w ∈ Cube.productBoundary m) (he : (w.2 i = 0 ∨ w.2 i = 1) → e = 0 ∨ e = 1) :
    (w.1, Function.update w.2 i e) ∈ Cube.productBoundary m := by
  rcases hw with h | h | ⟨j, hj⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · apply Or.inr ∘ Or.inr
    refine ⟨j, ?_⟩
    change Function.update w.2 i e j = 0 ∨ Function.update w.2 i e j = 1
    rcases eq_or_ne j i with rfl | hji
    · rw [Function.update_self]
      exact he hj
    · rwa [Function.update_of_ne hji]

private theorem mapsTo_concatenateAt {Y : Type*} [TopologicalSpace Y] {m : ℕ} {B : Set Y}
    (i : Fin m) {f g : C(I × I^Fin m, Y)}
    (hf : MapsTo f (Cube.productBoundary m) B) (hg : MapsTo g (Cube.productBoundary m) B)
    (h : ∀ s t, f (s, Function.update t i 1) = g (s, Function.update t i 0)) :
    MapsTo (concatenateAt i f g h) (Cube.productBoundary m) B := by
  intro w hw
  change (if (w.2 i : ℝ) ≤ 1 / 2 then f (w.1, Function.update w.2 i (projIcc 0 1 zero_le_one (2 * w.2 i)))
    else g (w.1, Function.update w.2 i (projIcc 0 1 zero_le_one (2 * w.2 i - 1)))) ∈ B
  split_ifs with hi
  · apply hf (update_mem_productBoundary hw ?_)
    rintro (hzero | hone)
    · exact Or.inl (by simp [hzero])
    · norm_num [hone] at hi
  · apply hg (update_mem_productBoundary hw ?_)
    rintro (hzero | hone)
    · norm_num [hzero] at hi
    · exact Or.inr (by norm_num [hone])

private theorem concatenate_homotopies {Y : Type*} [TopologicalSpace Y] {m : ℕ} {B : Set Y}
    (i : Fin m) {f g f' g' : C(I × I^Fin m, Y)}
    {h : ∀ s z, f (s, Function.update z i 1) = g (s, Function.update z i 0)}
    {h' : ∀ s z, f' (s, Function.update z i 1) = g' (s, Function.update z i 0)}
    (F : f.HomotopyWith f' fun k ↦ MapsTo k (productBoundary m) B)
    (G : g.HomotopyWith g' fun k ↦ MapsTo k (productBoundary m) B)
    (hFG : ∀ t s z, F (t, (s, Function.update z i 1)) = G (t, (s, Function.update z i 0))) :
    (concatenateAt i f g h).HomotopicWith (concatenateAt i f' g' h') fun k ↦
      MapsTo k (productBoundary m) B := by
  let a := Homeomorph.prodAssoc I I (I^Fin m)
  let e : C((I × I) × I^Fin m, I × (I × I^Fin m)) := ⟨a, a.continuous⟩
  let H := (concatenateAt i (F.toContinuousMap.comp e) (G.toContinuousMap.comp e)
    fun r z ↦ hFG r.1 r.2 z).comp ⟨a.symm, a.symm.continuous⟩
  have hH (t : I) (w : I × I^Fin m) : H (t, w) = if (w.2 i : ℝ) ≤ 1 / 2
      then F (t, (w.1, Function.update w.2 i (projIcc 0 1 zero_le_one (2 * w.2 i))))
      else G (t, (w.1, Function.update w.2 i (projIcc 0 1 zero_le_one (2 * w.2 i - 1)))) := rfl
  refine ⟨{
    toContinuousMap := H
    map_zero_left := fun w ↦ by
      change H (0,w) = _
      rw [hH]
      simp only [ContinuousMap.HomotopyWith.apply_zero]
      rfl
    map_one_left := fun w ↦ by
      change H (1,w) = _
      rw [hH]
      simp only [ContinuousMap.HomotopyWith.apply_one]
      rfl
    prop' := fun t ↦ (mapsTo_concatenateAt i (F.prop t) (G.prop t) fun r z ↦ hFG t r z).congr
      fun w _ ↦ hH t w }⟩

private theorem concatenateAt_relative {X : BasedTopPair.{u}} {m : ℕ} (i : Fin m)
    (p q : RelGenLoop (Fin m) X)
    (h : ∀ s z, p.val (s, Function.update z i 1) = q.val (s, Function.update z i 0)) :
    concatenateAt i p.val q.val h = (RelGenLoop.transAt i p q).val := by
  apply ContinuousMap.ext
  rintro ⟨s,z⟩
  exact (RelGenLoop.transAt_apply i p q s z).symm

private def hornMotion {X : BasedTopPair.{u}} {m : ℕ}
    (f : C(I × I^Fin m, X.pair.fst)) (z₀ : I^Fin m) {a : X.pair.snd}
    (γ : Path a X.basepoint) (hγ : X.pair.map a = f (1, z₀)) : C(I × (I × I^Fin m), X.pair.fst) where
  toFun r := if (r.1 : ℝ) ≤ 1 / 2
    then f (contractBoxToward z₀ (projIcc 0 1 zero_le_one (2 * r.1)) r.2)
    else X.pair.map (γ (projIcc 0 1 zero_le_one (2 * (r.1 : ℝ) - 1)))
  continuous_toFun := by
    refine Continuous.if_le ?_ (X.pair.map.hom.continuous.comp (γ.continuous.comp (by fun_prop)))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun r hr ↦ ?_
    · have hparam : Continuous fun r : I × (I × I^Fin m) ↦ (projIcc (0 : ℝ) 1 zero_le_one (2 * (r.1 : ℝ)), r.2) := by
        fun_prop
      exact f.continuous.comp ((continuous_contractBoxToward z₀).comp hparam)
    · rw [hr]
      have h₀ : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2) - 1) = 0 := by norm_num
      have h₁ : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = 1 := by norm_num
      rw [h₀, h₁, contractBoxToward_one, γ.source, hγ]

private theorem hornMotion_zero {X : BasedTopPair.{u}} {m : ℕ}
    (f : C(I × I^Fin m, X.pair.fst)) (z₀ : I^Fin m) {a : X.pair.snd}
    (γ : Path a X.basepoint) (hγ) (w : I × I^Fin m) : hornMotion f z₀ γ hγ (0, w) = f w := by
  change (if ((0 : I) : ℝ) ≤ 1 / 2 then f (contractBoxToward z₀ _ w) else _) = f w
  norm_num [contractBoxToward_zero]

private theorem hornMotion_one {X : BasedTopPair.{u}} {m : ℕ}
    (f : C(I × I^Fin m, X.pair.fst)) (z₀ : I^Fin m) {a : X.pair.snd}
    (γ : Path a X.basepoint) (hγ) (w : I × I^Fin m) :
    hornMotion f z₀ γ hγ (1, w) = X.pair.map X.basepoint := by
  change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else
    X.pair.map (γ (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1)))) = _
  norm_num [γ.target]

private theorem hornMotion_mem {X : BasedTopPair.{u}} {m : ℕ}
    {f : C(I × I^Fin m, X.pair.fst)} (hf : MapsTo f (productBoundary m) (range X.pair.map))
    (z₀ : I^Fin m) {a : X.pair.snd} (γ : Path a X.basepoint) (hγ) (u : I)
    {w : I × I^Fin m} (hw : w ∈ openBox m) : hornMotion f z₀ γ hγ (u, w) ∈ range X.pair.map := by
  change (if (u : ℝ) ≤ 1 / 2 then f (contractBoxToward z₀ _ w) else _) ∈ range X.pair.map
  split_ifs
  · exact hf (Or.inr (contractBoxToward_mem z₀ _ hw))
  · exact mem_range_self _

private theorem normalize_concatenation {X : BasedTopPair.{u}} {m : ℕ}
    [PathConnectedSpace X.pair.snd] (i : Fin m) {f g : C(I × I^Fin m, X.pair.fst)}
    (hf : MapsTo f (productBoundary m) (range X.pair.map))
    (hg : MapsTo g (productBoundary m) (range X.pair.map))
    (h : ∀ s z, f (s, Function.update z i 1) = g (s, Function.update z i 0)) :
    ∃ p q : RelGenLoop (Fin m) X,
      (f.HomotopicWith p.val fun k ↦ MapsTo k (productBoundary m) (range X.pair.map)) ∧
      (g.HomotopicWith q.val fun k ↦ MapsTo k (productBoundary m) (range X.pair.map)) ∧
      (concatenateAt i f g h).HomotopicWith (RelGenLoop.transAt i p q).val
        (fun k ↦ MapsTo k (productBoundary m) (range X.pair.map)) := by
  let z₀ : I^Fin m := fun _ ↦ 0
  obtain ⟨a, ha⟩ := hf (show (1, Function.update z₀ i 1) ∈ productBoundary m from Or.inr (Or.inl rfl))
  obtain ⟨γ⟩ := PathConnectedSpace.joined a X.basepoint
  let Bf := hornMotion f (Function.update z₀ i 1) γ ha
  let Bg := hornMotion g (Function.update z₀ i 0) γ (ha.trans (h 1 z₀))
  let incl : C(I × ↥(openBox m), I × (I × I^Fin m)) :=
    ⟨fun w ↦ (w.1, w.2.val), continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have hBf (w : I × ↥(openBox m)) : Bf.comp incl w ∈ range X.pair.map :=
    hornMotion_mem hf _ γ ha w.1 w.2.property
  have hBg (w : I × ↥(openBox m)) : Bg.comp incl w ∈ range X.pair.map :=
    hornMotion_mem hg _ γ (ha.trans (h 1 z₀)) w.1 w.2.property
  let Mf := X.pair.liftContinuousMap (Bf.comp incl) hBf
  let Mg := X.pair.liftContinuousMap (Bg.comp incl) hBg
  obtain ⟨p,F,hF⟩ := RelGenLoop.exists_homotopy_with_prescribed_openBox_motion f hf Mf
    (fun w ↦ (X.pair.map_liftContinuousMap_apply _ _ (0, w)).trans (hornMotion_zero f (Function.update z₀ i 1) γ ha w.val))
    (fun w ↦ X.pair.isEmbedding_map.injective
      ((X.pair.map_liftContinuousMap_apply _ _ (1,w)).trans (hornMotion_one f (Function.update z₀ i 1) γ ha w.val)))
  obtain ⟨q,G,hG⟩ := RelGenLoop.exists_homotopy_with_prescribed_openBox_motion g hg Mg
    (fun w ↦ (X.pair.map_liftContinuousMap_apply _ _ (0, w)).trans (hornMotion_zero g (Function.update z₀ i 0) γ (ha.trans (h 1 z₀)) w.val))
    (fun w ↦ X.pair.isEmbedding_map.injective
      ((X.pair.map_liftContinuousMap_apply _ _ (1,w)).trans (hornMotion_one g (Function.update z₀ i 0) γ (ha.trans (h 1 z₀)) w.val)))
  have hFG (u s : I) (z : I^Fin m) :
      F (u, (s, Function.update z i 1)) = G (u, (s, Function.update z i 0)) := by
    let w₁ : openBox m := ⟨(s, Function.update z i 1), Or.inr ⟨i, Or.inr (by simp)⟩⟩
    let w₀ : openBox m := ⟨(s, Function.update z i 0), Or.inr ⟨i, Or.inl (by simp)⟩⟩
    refine (hF u w₁).trans ((X.pair.map_liftContinuousMap_apply _ _ (u, w₁)).trans ?_)
    refine Eq.trans ?_ (((hG u w₀).trans (X.pair.map_liftContinuousMap_apply _ _ (u, w₀))).symm)
    change Bf (u, (s, Function.update z i 1)) = Bg (u, (s, Function.update z i 0))
    simp only [Bf, Bg, hornMotion, ContinuousMap.coe_mk]
    split_ifs
    · rw [contractBoxToward_update, contractBoxToward_update]
      exact h _ _
    · rfl
  have h' (s : I) (z : I^Fin m) : p.val (s, Function.update z i 1) = q.val (s, Function.update z i 0) :=
    (F.apply_one _).symm.trans ((hFG 1 s z).trans (G.apply_one _))
  refine ⟨p, q, ⟨F⟩, ⟨G⟩, ?_⟩
  rw [← concatenateAt_relative i p q h']
  exact concatenate_homotopies i F G hFG

private def leftInterval : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one ((t : ℝ) / 2), by fun_prop⟩

private def rightInterval : C(I, I) :=
  ⟨fun t ↦ projIcc 0 1 zero_le_one (((t : ℝ) + 1) / 2), by fun_prop⟩

private theorem leftInterval_coe (t : I) : (leftInterval t : ℝ) = (t : ℝ) / 2 := by
  change ((projIcc 0 1 zero_le_one ((t : ℝ) / 2) : I) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith [t.property.1], by linarith [t.property.2]⟩]

private theorem rightInterval_coe (t : I) : (rightInterval t : ℝ) = ((t : ℝ) + 1) / 2 := by
  change ((projIcc 0 1 zero_le_one (((t : ℝ) + 1) / 2) : I) : ℝ) = _
  rw [projIcc_of_mem _ ⟨by linarith [t.property.1], by linarith [t.property.2]⟩]

private def reparametrizeAt {m : ℕ} (i : Fin m) (a : C(I,I)) : C(I × I^Fin m, I × I^Fin m) :=
  ⟨fun z ↦ (z.1, Function.update z.2 i (a (z.2 i))), by fun_prop⟩

private theorem mapsTo_leftHalf_product {Y : Type*} [TopologicalSpace Y] {m : ℕ} {B : Set Y}
    (i : Fin m) {c : C(I × I^Fin m, Y)} (hc : MapsTo c (productBoundary m) B)
    (hwall : ∀ z : I × I^Fin m, (z.2 i : ℝ) = 1 / 2 → c z ∈ B) :
    MapsTo (c.comp (reparametrizeAt i leftInterval)) (productBoundary m) B := by
  intro w hw
  change c (w.1, Function.update w.2 i (leftInterval (w.2 i))) ∈ B
  by_cases h : w.2 i = 1
  · apply hwall
    simp only [Function.update_self, h, leftInterval_coe, Icc.coe_one]
  · apply hc (update_mem_productBoundary hw ?_)
    intro hEnds
    have hzero := hEnds.resolve_right h
    left
    apply Subtype.ext
    rw [hzero, leftInterval_coe]
    norm_num

private theorem mapsTo_rightHalf_product {Y : Type*} [TopologicalSpace Y] {m : ℕ} {B : Set Y}
    (i : Fin m) {c : C(I × I^Fin m, Y)} (hc : MapsTo c (productBoundary m) B)
    (hwall : ∀ z : I × I^Fin m, (z.2 i : ℝ) = 1 / 2 → c z ∈ B) :
    MapsTo (c.comp (reparametrizeAt i rightInterval)) (productBoundary m) B := by
  intro w hw
  change c (w.1, Function.update w.2 i (rightInterval (w.2 i))) ∈ B
  by_cases h : w.2 i = 0
  · apply hwall
    simp only [Function.update_self, h, rightInterval_coe, Icc.coe_zero, zero_add]
  · apply hc (update_mem_productBoundary hw ?_)
    intro hEnds
    have hone := hEnds.resolve_left h
    right
    apply Subtype.ext
    rw [hone, rightInterval_coe]
    norm_num

private theorem half_product_agree {Y : Type*} [TopologicalSpace Y] {m : ℕ} (i : Fin m)
    (c : C(I × I^Fin m, Y)) (s : I) (z : I^Fin m) :
    (c.comp (reparametrizeAt i leftInterval)) (s, Function.update z i 1) =
      (c.comp (reparametrizeAt i rightInterval)) (s, Function.update z i 0) := by
  change c (s, Function.update (Function.update z i 1) i (leftInterval (Function.update z i 1 i))) =
    c (s, Function.update (Function.update z i 0) i (rightInterval (Function.update z i 0 i)))
  simp only [Function.update_self, Function.update_idem]
  have h : leftInterval (1 : I) = rightInterval (0 : I) := by
    apply Subtype.ext
    rw [leftInterval_coe, rightInterval_coe]
    norm_num
  rw [h]

private theorem concatenate_half_product {Y : Type*} [TopologicalSpace Y] {m : ℕ} (i : Fin m)
    (c : C(I × I^Fin m, Y)) :
    concatenateAt i (c.comp (reparametrizeAt i leftInterval)) (c.comp (reparametrizeAt i rightInterval))
      (half_product_agree i c) = c := by
  apply ContinuousMap.ext
  rintro ⟨s,z⟩
  change (if (z i : ℝ) ≤ 1 / 2 then c (s, Function.update (Function.update z i _) i
      (leftInterval (Function.update z i _ i))) else c (s, Function.update (Function.update z i _) i
        (rightInterval (Function.update z i _ i)))) = c (s, z)
  simp only [Function.update_self, Function.update_idem]
  split_ifs with h
  · have h' : leftInterval (projIcc 0 1 zero_le_one (2 * (z i : ℝ))) = z i := by
      apply Subtype.ext
      rw [leftInterval_coe, projIcc_of_mem _ ⟨by linarith [(z i).property.1], by linarith⟩]
      ring
    rw [h', Function.update_eq_self]
  · have h' : rightInterval (projIcc 0 1 zero_le_one (2 * (z i : ℝ) - 1)) = z i := by
      apply Subtype.ext
      rw [rightInterval_coe, projIcc_of_mem _ ⟨by linarith, by linarith [(z i).property.2]⟩]
      ring
    rw [h', Function.update_eq_self]

private theorem split_update_succ {m : ℕ} (i : Fin m) (z : I^Fin (m + 1)) (e : I) :
    Cube.split m (Function.update z i.succ e) = (z 0, Function.update (Fin.tail z) i e) := by
  rw [Cube.split_apply]
  apply Prod.ext
  · change Function.update z i.succ e 0 = z 0
    rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · funext j
    change Function.update z i.succ e j.succ = Function.update (Fin.tail z) i e j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · rw [Function.update_of_ne (fun h ↦ hji (Fin.succ_injective _ h)), Function.update_of_ne hji]
      rfl

private theorem precompose_split_homotopic {X : BasedTopPair.{u}} {m : ℕ}
    {f g : C(I × I^Fin m, X.pair.fst)}
    (h : f.HomotopicWith g fun k ↦ MapsTo k (productBoundary m) (range X.pair.map)) :
    (f.comp ⟨Cube.split m, (Cube.split m).continuous⟩).HomotopicWith
      (g.comp ⟨Cube.split m, (Cube.split m).continuous⟩) fun k ↦
      MapsTo k (Cube.boundary (Fin (m + 1))) (range X.pair.map) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toHomotopy := H.toHomotopy.compContinuousMap ⟨Cube.split m, (Cube.split m).continuous⟩
    prop' := fun t _ hz ↦ H.prop t ((Cube.split_mem_productBoundary _).2 hz) }⟩

/-- Subdivision in a transverse coordinate writes the actual relative class as the product of
the two half-cube classes, in the order of based concatenation. -/
theorem fullBoundaryClass_split_succ {X : BasedTopPair.{u}} [SimplyConnectedSpace X.pair.snd]
    {n : ℕ} {c : C(I^Fin (n + 2), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range X.pair.map))
    (i : Fin (n + 1)) (hwall : ∀ z, (z i.succ : ℝ) = 1 / 2 → c z ∈ range X.pair.map) :
    ∃ hL : MapsTo (c.comp (cubeLeftHalf i.succ)) (Cube.boundary (Fin (n + 2))) (range X.pair.map),
      ∃ hR : MapsTo (c.comp (cubeRightHalf i.succ)) (Cube.boundary (Fin (n + 2))) (range X.pair.map),
        fullBoundaryClass c hc = fullBoundaryClass (c.comp (cubeRightHalf i.succ)) hR *
          fullBoundaryClass (c.comp (cubeLeftHalf i.succ)) hL := by
  let e := Cube.split (n + 1)
  let c' := c.comp ⟨e.symm, e.symm.continuous⟩
  let f := c'.comp (reparametrizeAt i leftInterval)
  let g := c'.comp (reparametrizeAt i rightInterval)
  have hc' : MapsTo c' (productBoundary (n + 1)) (range X.pair.map) := fun w hw ↦
    hc ((Cube.split_mem_productBoundary _).1 (by simpa [e] using hw))
  have hsplit (w : I × I^Fin (n + 1)) : (e.symm w : I^Fin (n + 2)) i.succ = w.2 i := by
    have hz := e.apply_symm_apply w
    rw [Cube.split_apply] at hz
    exact congrArg (fun w : I × I^Fin (n + 1) ↦ w.2 i) hz
  have hwall' (w : I × I^Fin (n + 1)) (hw : (w.2 i : ℝ) = 1 / 2) : c' w ∈ range X.pair.map := by
    apply hwall
    change ((e.symm w) i.succ : ℝ) = 1 / 2
    rwa [hsplit]
  have hf := mapsTo_leftHalf_product i hc' hwall'
  have hg := mapsTo_rightHalf_product i hc' hwall'
  obtain ⟨p, q, hp, hq, hpq⟩ := normalize_concatenation i hf hg (half_product_agree i c')
  rw [concatenate_half_product] at hpq
  have hL' : f.comp ⟨e, e.continuous⟩ = c.comp (cubeLeftHalf i.succ) := by
    apply ContinuousMap.ext
    intro z
    change c (e.symm ((e z).1, Function.update (e z).2 i (leftInterval ((e z).2 i)))) = _
    simp only [e, Cube.split_apply]
    change c (e.symm (z 0, Function.update (Fin.tail z) i (leftInterval (z i.succ)))) = _
    rw [← split_update_succ, e.symm_apply_apply]
    rfl
  have hR' : g.comp ⟨e, e.continuous⟩ = c.comp (cubeRightHalf i.succ) := by
    apply ContinuousMap.ext
    intro z
    change c (e.symm ((e z).1, Function.update (e z).2 i (rightInterval ((e z).2 i)))) = _
    simp only [e, Cube.split_apply]
    change c (e.symm (z 0, Function.update (Fin.tail z) i (rightInterval (z i.succ)))) = _
    rw [← split_update_succ, e.symm_apply_apply]
    rfl
  have hc'' : c'.comp ⟨e, e.continuous⟩ = c := by
    apply ContinuousMap.ext
    intro z
    change c (e.symm (e z)) = _
    rw [e.symm_apply_apply]
  have hp' := precompose_split_homotopic hp
  have hq' := precompose_split_homotopic hq
  have hpq' := precompose_split_homotopic hpq
  change (f.comp ⟨e, e.continuous⟩).HomotopicWith (RelGenLoop.toSingularCube p) _ at hp'
  change (g.comp ⟨e, e.continuous⟩).HomotopicWith (RelGenLoop.toSingularCube q) _ at hq'
  change (c'.comp ⟨e, e.continuous⟩).HomotopicWith (RelGenLoop.toSingularCube (RelGenLoop.transAt i p q)) _ at hpq'
  rw [hL'] at hp'
  rw [hR'] at hq'
  rw [hc''] at hpq'
  let hL : MapsTo (c.comp (cubeLeftHalf i.succ)) (Cube.boundary (Fin (n + 2))) (range X.pair.map) := by
    intro z hz
    rw [← hL']
    exact hf ((Cube.split_mem_productBoundary _).2 hz)
  let hR : MapsTo (c.comp (cubeRightHalf i.succ)) (Cube.boundary (Fin (n + 2))) (range X.pair.map) := by
    intro z hz
    rw [← hR']
    exact hg ((Cube.split_mem_productBoundary _).2 hz)
  refine ⟨hL, hR, ?_⟩
  rw [fullBoundaryClass_eq_mk _ hp', fullBoundaryClass_eq_mk _ hq', fullBoundaryClass_eq_mk _ hpq']
  exact (RelHomotopySet.mul_spec i q p).symm

private theorem cubeOnSquare_prodSwap_update {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (z : I^Fin m) (a : I) :
    cubeOnSquare i j .prodSwap (Function.update z j a) =
      Function.update (cubeOnSquare i j .prodSwap z) i a := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · rw [cubeOnSquare_apply_left hij, Function.update_self]
    change a = Function.update (cubeOnSquare k j .prodSwap z) k a k
    rw [Function.update_self]
  rcases eq_or_ne k j with rfl | hkj
  · rw [cubeOnSquare_apply_right, Function.update_of_ne hki, cubeOnSquare_apply_right]
    exact Function.update_of_ne hij _ _
  · rw [cubeOnSquare_apply_of_ne hki hkj, Function.update_of_ne hki, cubeOnSquare_apply_of_ne hki hkj,
      Function.update_of_ne hkj]

private theorem cubeOnSquare_prodSwap_involutive {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Function.Involutive (cubeOnSquare i j .prodSwap) := by
  intro z
  funext k
  rcases eq_or_ne k i with rfl | hki
  · rw [cubeOnSquare_apply_left hij]
    exact cubeOnSquare_apply_right _ z
  rcases eq_or_ne k j with rfl | hkj
  · rw [cubeOnSquare_apply_right]
    exact cubeOnSquare_apply_left hij _ z
  · rw [cubeOnSquare_apply_of_ne hki hkj, cubeOnSquare_apply_of_ne hki hkj]

private theorem fullBoundaryClass_congr_eq {X : BasedTopPair.{u}} [SimplyConnectedSpace X.pair.snd]
    {n : ℕ} {c c' : C(I^Fin (n + 1), X.pair.fst)} (h : c = c')
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map))
    (hc' : MapsTo c' (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :
    fullBoundaryClass c hc = fullBoundaryClass c' hc' := by
  subst c'
  rfl

/-- A dividing wall in the embedded subspace makes the relative class the product of the classes
of the two half-cubes, for every coordinate. -/
theorem fullBoundaryClass_split {X : BasedTopPair.{u}} [SimplyConnectedSpace X.pair.snd]
    {n : ℕ} {c : C(I^Fin (n + 2), X.pair.fst)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range X.pair.map))
    (i : Fin (n + 2)) (hwall : ∀ z, (z i : ℝ) = 1 / 2 → c z ∈ range X.pair.map) :
    ∃ hL : MapsTo (c.comp (cubeLeftHalf i)) (Cube.boundary (Fin (n + 2))) (range X.pair.map),
      ∃ hR : MapsTo (c.comp (cubeRightHalf i)) (Cube.boundary (Fin (n + 2))) (range X.pair.map),
        fullBoundaryClass c hc = fullBoundaryClass (c.comp (cubeRightHalf i)) hR *
          fullBoundaryClass (c.comp (cubeLeftHalf i)) hL := by
  induction i using Fin.cases with
  | succ i => exact fullBoundaryClass_split_succ hc i hwall
  | zero =>
    let j : Fin (n + 1) := 0
    have hne : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    let S : C(I^Fin (n + 2), I^Fin (n + 2)) := cubeOnSquare 0 j.succ .prodSwap
    have hS : MapsTo S (Cube.boundary (Fin (n + 2))) (Cube.boundary (Fin (n + 2))) :=
      mapsTo_cubeOnSquare_prodSwap hne
    have hS₀ (z : I^Fin (n + 2)) : S z 0 = z j.succ := cubeOnSquare_apply_left hne _ z
    have hwall' (z : I^Fin (n + 2)) (hz : (z j.succ : ℝ) = 1 / 2) : (c.comp S) z ∈ range X.pair.map := by
      apply hwall
      rwa [hS₀]
    have hcS : MapsTo (c.comp S) (Cube.boundary (Fin (n + 2))) (range X.pair.map) :=
      fun _ hz ↦ hc (hS hz)
    obtain ⟨hL', hR', hprod⟩ := fullBoundaryClass_split_succ (c := c.comp S) hcS j hwall'
    have hLeft : (c.comp S).comp (cubeLeftHalf j.succ) = (c.comp (cubeLeftHalf 0)).comp S := by
      apply ContinuousMap.ext
      intro z
      change c (S (Function.update z j.succ (projIcc 0 1 zero_le_one ((z j.succ : ℝ) / 2)))) =
        c (Function.update (S z) 0 (projIcc 0 1 zero_le_one ((S z 0 : ℝ) / 2)))
      rw [hS₀, cubeOnSquare_prodSwap_update hne]
    have hRight : (c.comp S).comp (cubeRightHalf j.succ) = (c.comp (cubeRightHalf 0)).comp S := by
      apply ContinuousMap.ext
      intro z
      change c (S (Function.update z j.succ (projIcc 0 1 zero_le_one (((z j.succ : ℝ) + 1) / 2)))) =
        c (Function.update (S z) 0 (projIcc 0 1 zero_le_one (((S z 0 : ℝ) + 1) / 2)))
      rw [hS₀, cubeOnSquare_prodSwap_update hne]
    have hS₂ (z : I^Fin (n + 2)) : S (S z) = z := cubeOnSquare_prodSwap_involutive hne z
    have hL : MapsTo (c.comp (cubeLeftHalf 0)) (Cube.boundary (Fin (n + 2))) (range X.pair.map) := by
      intro z hz
      have h := hL' (hS hz)
      rw [hLeft, ContinuousMap.comp_apply, hS₂] at h
      exact h
    have hR : MapsTo (c.comp (cubeRightHalf 0)) (Cube.boundary (Fin (n + 2))) (range X.pair.map) := by
      intro z hz
      have h := hR' (hS hz)
      rw [hRight, ContinuousMap.comp_apply, hS₂] at h
      exact h
    have hLS : MapsTo ((c.comp (cubeLeftHalf 0)).comp S) (Cube.boundary (Fin (n + 2)))
        (range X.pair.map) := fun _ hz ↦ hL (hS hz)
    have hRS : MapsTo ((c.comp (cubeRightHalf 0)).comp S) (Cube.boundary (Fin (n + 2)))
        (range X.pair.map) := fun _ hz ↦ hR (hS hz)
    have hClassC := fullBoundaryClass_cubeOnSquare_prodSwap hc hne
    have hClassL := (fullBoundaryClass_congr_eq hLeft hL' hLS).trans
      (fullBoundaryClass_cubeOnSquare_prodSwap hL hne)
    have hClassR := (fullBoundaryClass_congr_eq hRight hR' hRS).trans
      (fullBoundaryClass_cubeOnSquare_prodSwap hR hne)
    change fullBoundaryClass (c.comp S) hcS = _ at hClassC
    rw [hClassC, hClassL, hClassR] at hprod
    let := RelHomotopySet.commGroupOfSimplyConnected X n
    refine ⟨hL, hR, ?_⟩
    have hInv := congrArg Inv.inv hprod
    simp only [mul_inv_rev, inv_inv] at hInv
    exact hInv.trans (mul_comm _ _)

end Cube
