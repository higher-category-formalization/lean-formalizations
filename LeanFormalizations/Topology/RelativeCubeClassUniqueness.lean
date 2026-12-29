/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.RelativeCubeFaceRelation
public import LeanFormalizations.Topology.RelativeCubeCompression
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Based classes of homotopies through full-boundary pairs

The deformation uses the boundary extension property in two different cubes:
first on the free face of a homotopy, with all its values in the subspace, and
then on the entire homotopy in the ambient space. This adapts the
[Tau Ceti pair homotopy method](https://github.com/TauCetiProject/TauCeti/blob/f5dcd9f0769ee52f239c814bed2c5e5ada20dfb5/TauCeti/AlgebraicTopology/Homotopy/Relative/Pair/Homotopy.lean)
using the traced loop only in the simply connected case.
-/

public section

noncomputable section

open Set
open scoped Topology unitInterval

universe u

namespace RelGenLoop

private def productBoundaryOver {T : Type*} (A : Set T) : Set (I × T) :=
  {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ A}

private theorem exists_boundary_homotopy_extension_of_homeomorph
    {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y] {n : ℕ}
    (e : (I^Fin n) ≃ₜ T) (A : Set T)
    (he : ∀ z, e z ∈ A ↔ z ∈ Cube.boundary (Fin n))
    (c : C(T, Y)) (D : C(I × A, Y)) (hD : ∀ z : A, D (0, z) = c z) :
    ∃ H : C(I × T, Y), (∀ z, H (0, z) = c z) ∧ ∀ t (z : A), H (t, z) = D (t, z) := by
  let eBoundary : C(↥(Cube.boundary (Fin n)), A) :=
    ⟨fun z ↦ ⟨e z, (he _).2 z.property⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let D' : C(I × ↥(Cube.boundary (Fin n)), Y) :=
    D.comp ⟨fun z ↦ (z.1, eBoundary z.2), continuous_fst.prodMk (eBoundary.continuous.comp continuous_snd)⟩
  let c' : C(I^Fin n, Y) := c.comp ⟨e, e.continuous⟩
  obtain ⟨H, hH₀, hH⟩ := Cube.exists_boundary_homotopy_extension c' D' (fun z ↦ hD (eBoundary z))
  refine ⟨H.comp ⟨fun z ↦ (z.1, e.symm z.2), continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩,
    fun z ↦ (hH₀ (e.symm z)).trans (congrArg c (e.apply_symm_apply z)), ?_⟩
  intro t z
  let z' : Cube.boundary (Fin n) := ⟨e.symm z, (he _).1 (by simp)⟩
  have hz : eBoundary z' = z := Subtype.ext (e.apply_symm_apply z)
  exact (hH t z').trans (congrArg (fun w ↦ D (t, w)) hz)

private theorem exists_boundary_homotopy_extension_product {Y : Type*} [TopologicalSpace Y]
    {n : ℕ} (c : C(I × I^Fin n, Y)) (D : C(I × ↥(Cube.productBoundary n), Y))
    (hD : ∀ z : Cube.productBoundary n, D (0, z) = c z) :
    ∃ H : C(I × (I × I^Fin n), Y), (∀ z, H (0, z) = c z) ∧
      ∀ t (z : Cube.productBoundary n), H (t, z) = D (t, z) :=
  exists_boundary_homotopy_extension_of_homeomorph (Cube.split n) _ Cube.split_mem_productBoundary c D hD

private theorem exists_boundary_homotopy_extension_product₂ {Y : Type*} [TopologicalSpace Y]
    {n : ℕ} (c : C(I × (I × I^Fin n), Y))
    (D : C(I × ↥(productBoundaryOver (Cube.productBoundary n)), Y))
    (hD : ∀ z : productBoundaryOver (Cube.productBoundary n), D (0, z) = c z) :
    ∃ H : C(I × (I × (I × I^Fin n)), Y), (∀ z, H (0, z) = c z) ∧
      ∀ t (z : productBoundaryOver (Cube.productBoundary n)), H (t, z) = D (t, z) := by
  let e := (Cube.split (n + 1)).trans ((Homeomorph.refl I).prodCongr (Cube.split n))
  refine exists_boundary_homotopy_extension_of_homeomorph e _ (fun z ↦ ?_) c D hD
  change (Cube.split (n + 1) z).1 = 0 ∨ (Cube.split (n + 1) z).1 = 1 ∨
    Cube.split n (Cube.split (n + 1) z).2 ∈ Cube.productBoundary n ↔ _
  rw [Cube.split_mem_productBoundary]
  exact Cube.split_mem_productBoundary z

private def glueEndcaps {T Y : Type*} (p q : T → Y) (K : I × (I × T) → Y)
    (r : I × (I × T)) : Y :=
  if r.2.1 = 0 then p r.2.2 else if r.2.1 = 1 then q r.2.2 else K r

private theorem glueEndcaps_zero {T Y : Type*} (p q : T → Y) (K : I × (I × T) → Y)
    (u : I) (z : T) : glueEndcaps p q K (u, (0, z)) = p z := by
  simp [glueEndcaps]

private theorem glueEndcaps_one {T Y : Type*} (p q : T → Y) (K : I × (I × T) → Y)
    (u : I) (z : T) : glueEndcaps p q K (u, (1, z)) = q z := by
  simp [glueEndcaps]

private theorem glueEndcaps_of_mem {T Y : Type*} {A : Set T}
    (p q : T → Y) (K : I × (I × T) → Y)
    (h₀ : ∀ u z, z ∈ A → K (u, (0, z)) = p z)
    (h₁ : ∀ u z, z ∈ A → K (u, (1, z)) = q z)
    (u t : I) {z : T} (hz : z ∈ A) : glueEndcaps p q K (u, (t, z)) = K (u, (t, z)) := by
  by_cases ht : t = 0
  · subst t
    rw [glueEndcaps_zero, h₀ _ _ hz]
  by_cases ht' : t = 1
  · subst t
    rw [glueEndcaps_one, h₁ _ _ hz]
  simp [glueEndcaps, ht, ht']

private theorem continuousOn_glueEndcaps {T Y : Type*} [TopologicalSpace T] [TopologicalSpace Y]
    {A : Set T} (hA : IsClosed A) (p q : C(T, Y)) (K : I × (I × T) → Y)
    (hK : ContinuousOn K {r | r.2.2 ∈ A})
    (h₀ : ∀ u z, z ∈ A → K (u, (0, z)) = p z)
    (h₁ : ∀ u z, z ∈ A → K (u, (1, z)) = q z) :
    ContinuousOn (glueEndcaps p q K) {r | r.2 ∈ productBoundaryOver A} := by
  let cap₀ : Set (I × (I × T)) := {r | r.2.1 = 0}
  let cap₁ : Set (I × (I × T)) := {r | r.2.1 = 1}
  let sides : Set (I × (I × T)) := {r | r.2.2 ∈ A}
  have cap₀Closed : IsClosed cap₀ := isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
  have cap₁Closed : IsClosed cap₁ := isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
  have sidesClosed : IsClosed sides := hA.preimage (continuous_snd.comp continuous_snd)
  have hcap₀ : ContinuousOn (glueEndcaps p q K) cap₀ := by
    refine (p.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn.congr ?_
    rintro ⟨u, t, z⟩ (rfl : t = 0)
    exact glueEndcaps_zero p q K u z
  have hcap₁ : ContinuousOn (glueEndcaps p q K) cap₁ := by
    refine (q.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn.congr ?_
    rintro ⟨u, t, z⟩ (rfl : t = 1)
    exact glueEndcaps_one p q K u z
  have hsides : ContinuousOn (glueEndcaps p q K) sides :=
    hK.congr fun ⟨u, t, _⟩ hz ↦ glueEndcaps_of_mem p q K h₀ h₁ u t hz
  exact hcap₀.union_of_isClosed (hcap₁.union_of_isClosed hsides cap₁Closed sidesClosed)
    cap₀Closed (cap₁Closed.union sidesClosed)

private theorem openBox_mem_productBoundary {n : ℕ} {w : I × I^Fin n}
    (hw : w ∈ Cube.openBox n) : w ∈ Cube.productBoundary n :=
  Or.inr hw

private theorem apply_on_openBox {X : BasedTopPair.{u}} {n : ℕ}
    (p : RelGenLoop (Fin n) X) {w : I × I^Fin n} (hw : w ∈ Cube.openBox n) :
    p w = X.pair.map X.basepoint := p.property.2 w.1 w.2 hw

/-- Deform the restriction of a pair homotopy to the top and sides to the basepoint,
keeping its time endpoints fixed on those faces. -/
private theorem exists_constant_openBox_motion {X : BasedTopPair.{u}} {n : ℕ}
    [SimplyConnectedSpace X.pair.snd] {p q : RelGenLoop (Fin n) X}
    (H : p.val.HomotopyWith q.val fun f ↦ MapsTo f (Cube.productBoundary n) (range X.pair.map)) :
    ∃ K : C(I × (I × (I × I^Fin n)), X.pair.fst),
      (∀ t w, K (0, (t, w)) = H (t, w)) ∧
      (∀ u t w, w ∈ Cube.openBox n → K (u, (t, w)) ∈ range X.pair.map) ∧
      (∀ u w, w ∈ Cube.openBox n → K (u, (0, w)) = X.pair.map X.basepoint) ∧
      (∀ u w, w ∈ Cube.openBox n → K (u, (1, w)) = X.pair.map X.basepoint) ∧
      ∀ t w, K (1, (t, w)) = X.pair.map X.basepoint := by
  let center := Cube.boxCenter n
  let g : C(I, X.pair.fst) := ⟨fun t ↦ H (t, center.val),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hg (t : I) : g t ∈ range X.pair.map :=
    H.prop t (openBox_mem_productBoundary center.property)
  let lift := X.pair.liftContinuousMap g hg
  have trace (t : I) : X.pair.map (lift t) = H (t, center.val) :=
    X.pair.map_liftContinuousMap_apply g hg t
  let γ : Path X.basepoint X.basepoint :=
    { toContinuousMap := lift
      source' := X.pair.isEmbedding_map.injective
        ((trace 0).trans ((H.apply_zero _).trans (apply_on_openBox p center.property)))
      target' := X.pair.isEmbedding_map.injective
        ((trace 1).trans ((H.apply_one _).trans (apply_on_openBox q center.property))) }
  obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic γ (Path.refl X.basepoint)
  let C := C(I × (I × I^Fin n), X.pair.fst)
  let constant : C := ContinuousMap.const _ (X.pair.map X.basepoint)
  let traced : C := g.comp ⟨Prod.fst, continuous_fst⟩
  let good (f : C) : Prop :=
    (∀ t w, w ∈ Cube.openBox n → f (t, w) ∈ range X.pair.map) ∧
    (∀ w, w ∈ Cube.openBox n → f (0, w) = X.pair.map X.basepoint) ∧
    (∀ w, w ∈ Cube.openBox n → f (1, w) = X.pair.map X.basepoint)
  let contraction : H.toContinuousMap.HomotopyWith traced good :=
    { toFun := fun r ↦ H (r.2.1, Cube.contractBox r.1 r.2.2)
      continuous_toFun := H.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (Cube.continuous_contractBox.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      map_zero_left := fun w ↦ congrArg (fun z ↦ H (w.1, z)) (Cube.contractBox_zero w.2)
      map_one_left := fun w ↦ congrArg (fun z ↦ H (w.1, z)) (Cube.contractBox_one w.2)
      prop' := fun u ↦
        ⟨fun t w hw ↦ H.prop t (openBox_mem_productBoundary (Cube.contractBox_mem u hw)),
          fun w hw ↦ (H.apply_zero _).trans (apply_on_openBox p (Cube.contractBox_mem u hw)),
          fun w hw ↦ (H.apply_one _).trans (apply_on_openBox q (Cube.contractBox_mem u hw))⟩ }
  let nullTrace : traced.HomotopyWith constant good :=
    { toFun := fun r ↦ X.pair.map (G (r.1, r.2.1))
      continuous_toFun := X.pair.map.hom.continuous.comp
        (G.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      map_zero_left := fun w ↦ (congrArg X.pair.map (G.apply_zero w.1)).trans (trace w.1)
      map_one_left := fun w ↦ congrArg X.pair.map (G.apply_one w.1)
      prop' := fun u ↦
        ⟨fun t _ _ ↦ mem_range_self (G (u, t)),
          fun _ _ ↦ congrArg X.pair.map (G.source u),
          fun _ _ ↦ congrArg X.pair.map (G.target u)⟩ }
  let K := contraction.trans nullTrace
  exact ⟨K.toContinuousMap, fun t w ↦ K.apply_zero (t, w),
    fun u t w ↦ (K.prop u).1 t w, fun u w ↦ (K.prop u).2.1 w, fun u w ↦ (K.prop u).2.2 w,
    fun t w ↦ K.apply_one (t, w)⟩

/-- For a simply connected embedded subspace, a homotopy through maps of full-boundary pairs
between based relative cubes can be replaced by a based relative homotopy. -/
theorem homotopic_of_fullBoundary_homotopic {X : BasedTopPair.{u}} {n : ℕ}
    [SimplyConnectedSpace X.pair.snd] {p q : RelGenLoop (Fin n) X}
    (h : p.val.HomotopicWith q.val fun f ↦ MapsTo f (Cube.productBoundary n) (range X.pair.map)) :
    Homotopic p q := by
  obtain ⟨H⟩ := h
  obtain ⟨K, hK₀, hKrange, hKp, hKq, hK₁⟩ := exists_constant_openBox_motion H
  -- Prescribe the boundary motion of the free face in the embedded subspace.
  let pBottom : C(I^Fin n, X.pair.fst) :=
    p.val.comp ⟨fun z ↦ (0, z), continuous_const.prodMk continuous_id⟩
  let qBottom : C(I^Fin n, X.pair.fst) :=
    q.val.comp ⟨fun z ↦ (0, z), continuous_const.prodMk continuous_id⟩
  let bottom (r : I × (I × I^Fin n)) := K (r.1, (r.2.1, (0, r.2.2)))
  have hbottom : Continuous bottom := by
    exact K.continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hbottom₀ (u : I) (z : I^Fin n) (hz : z ∈ Cube.boundary (Fin n)) :
      bottom (u, (0, z)) = pBottom z :=
    (hKp u (0, z) (Or.inr hz)).trans (apply_on_openBox p (Or.inr hz)).symm
  have hbottom₁ (u : I) (z : I^Fin n) (hz : z ∈ Cube.boundary (Fin n)) :
      bottom (u, (1, z)) = qBottom z :=
    (hKq u (0, z) (Or.inr hz)).trans (apply_on_openBox q (Or.inr hz)).symm
  let bottomBoundary := glueEndcaps pBottom qBottom bottom
  have hbottomBoundary : ContinuousOn bottomBoundary {r | r.2 ∈ Cube.productBoundary n} :=
    continuousOn_glueEndcaps Cube.isClosed_fullBoundary pBottom qBottom bottom
      hbottom.continuousOn hbottom₀ hbottom₁
  have hbottomRange (u : I) (w : Cube.productBoundary n) :
      bottomBoundary (u, w.val) ∈ range X.pair.map := by
    obtain ⟨⟨t,z⟩, ht | ht | hz⟩ := w
    · obtain rfl : t = 0 := ht
      dsimp only [bottomBoundary]
      rw [glueEndcaps_zero]
      exact apply_zero_mem_range p z
    · obtain rfl : t = 1 := ht
      dsimp only [bottomBoundary]
      rw [glueEndcaps_one]
      exact apply_zero_mem_range q z
    · change z ∈ Cube.boundary (Fin n) at hz
      dsimp only [bottomBoundary]
      rw [glueEndcaps_of_mem pBottom qBottom bottom hbottom₀ hbottom₁ u t hz]
      exact hKrange u t (0, z) (Or.inr hz)
  let bottomStart : C(I × I^Fin n, range X.pair.map) :=
    ⟨fun w ↦ ⟨H (w.1, (0, w.2)), H.prop w.1 (Or.inl rfl)⟩,
      (H.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).subtype_mk _⟩
  let bottomMotion : C(I × ↥(Cube.productBoundary n), range X.pair.map) :=
    ⟨fun r ↦ ⟨bottomBoundary (r.1, r.2.val), hbottomRange r.1 r.2⟩,
      (hbottomBoundary.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun r ↦ r.2.property).subtype_mk _⟩
  have hbottomStart (w : Cube.productBoundary n) : bottomMotion (0, w) = bottomStart w.val := by
    apply Subtype.ext
    obtain ⟨⟨t,z⟩, ht | ht | hz⟩ := w
    · obtain rfl : t = 0 := ht
      change bottomBoundary (0, (0, z)) = H (0, (0, z))
      dsimp only [bottomBoundary]
      rw [glueEndcaps_zero]
      exact (H.apply_zero _).symm
    · obtain rfl : t = 1 := ht
      change bottomBoundary (0, (1, z)) = H (1, (0, z))
      dsimp only [bottomBoundary]
      rw [glueEndcaps_one]
      exact (H.apply_one _).symm
    · change z ∈ Cube.boundary (Fin n) at hz
      change bottomBoundary (0, (t, z)) = H (t, (0, z))
      dsimp only [bottomBoundary]
      rw [glueEndcaps_of_mem pBottom qBottom bottom hbottom₀ hbottom₁ 0 t hz]
      exact hK₀ t (0, z)
  obtain ⟨L, hL₀, hL⟩ := exists_boundary_homotopy_extension_product bottomStart bottomMotion hbottomStart
  have hLp (u : I) (z : I^Fin n) : (L (u, (0, z))).val = p (0, z) :=
    (congrArg Subtype.val (hL u ⟨(0, z), Or.inl rfl⟩)).trans (glueEndcaps_zero pBottom qBottom bottom u z)
  have hLq (u : I) (z : I^Fin n) : (L (u, (1, z))).val = q (0, z) :=
    (congrArg Subtype.val (hL u ⟨(1, z), Or.inr (Or.inl rfl)⟩)).trans
      (glueEndcaps_one pBottom qBottom bottom u z)
  have hLside (u t : I) {z : I^Fin n} (hz : z ∈ Cube.boundary (Fin n)) :
      (L (u, (t, z))).val = K (u, (t, (0, z))) :=
    (congrArg Subtype.val (hL u ⟨(t, z), Or.inr (Or.inr hz)⟩)).trans
      (glueEndcaps_of_mem pBottom qBottom bottom hbottom₀ hbottom₁ u t hz)
  -- Assemble the motion of the free face and of the horn, and freeze the endcaps in time.
  let outer (r : I × (I × (I × I^Fin n))) : X.pair.fst :=
    if r.2.2.1 = 0 then (L (r.1, (r.2.1, r.2.2.2))).val else K r
  have houterBottom (u t : I) (z : I^Fin n) : outer (u, (t, (0, z))) = (L (u, (t, z))).val := by
    simp [outer]
  have houterHorn (u t : I) {w : I × I^Fin n} (hw : w ∈ Cube.openBox n) :
      outer (u, (t, w)) = K (u, (t, w)) := by
    obtain ⟨s,z⟩ := w
    by_cases hs : s = 0
    · subst s
      exact (houterBottom u t z).trans (hLside u t (hw.resolve_left zero_ne_one))
    · exact ite_eq_right hs
  have houterP (u : I) (w : I × I^Fin n) (hw : w ∈ Cube.productBoundary n) :
      outer (u, (0, w)) = p w := by
    rcases hw with hs | hs
    · obtain ⟨s,z⟩ := w
      obtain rfl : s = 0 := hs
      exact (houterBottom u 0 z).trans (hLp u z)
    · exact (houterHorn u 0 hs).trans ((hKp u w hs).trans (apply_on_openBox p hs).symm)
  have houterQ (u : I) (w : I × I^Fin n) (hw : w ∈ Cube.productBoundary n) :
      outer (u, (1, w)) = q w := by
    rcases hw with hs | hs
    · obtain ⟨s,z⟩ := w
      obtain rfl : s = 0 := hs
      exact (houterBottom u 1 z).trans (hLq u z)
    · exact (houterHorn u 1 hs).trans ((hKq u w hs).trans (apply_on_openBox q hs).symm)
  let free := {r : I × (I × (I × I^Fin n)) | r.2.2.1 = 0}
  let horn := {r : I × (I × (I × I^Fin n)) | r.2.2 ∈ Cube.openBox n}
  have hfreeClosed : IsClosed free := isClosed_eq
    (continuous_fst.comp (continuous_snd.comp continuous_snd)) continuous_const
  have hhornClosed : IsClosed horn := Cube.isClosed_openBox.preimage (continuous_snd.comp continuous_snd)
  have hfree : ContinuousOn outer free := by
    refine (continuous_subtype_val.comp (L.continuous.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).continuousOn.congr ?_
    rintro ⟨u,t,s,z⟩ (rfl : s = 0)
    exact houterBottom u t z
  have hhorn : ContinuousOn outer horn :=
    K.continuous.continuousOn.congr fun ⟨u,t,_⟩ hw ↦ houterHorn u t hw
  have houterClosed : IsClosed (Cube.productBoundary n) :=
    (isClosed_eq continuous_fst continuous_const).union Cube.isClosed_openBox
  let stitched := glueEndcaps p.val q.val outer
  have hstitched : ContinuousOn stitched {r | r.2 ∈ productBoundaryOver (Cube.productBoundary n)} :=
    continuousOn_glueEndcaps houterClosed p.val q.val outer (hfree.union_of_isClosed hhorn hfreeClosed hhornClosed)
      houterP houterQ
  let motion : C(I × ↥(productBoundaryOver (Cube.productBoundary n)), X.pair.fst) :=
    ⟨fun r ↦ stitched (r.1, r.2.val), hstitched.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) fun r ↦ r.2.property⟩
  have hmotion (w : productBoundaryOver (Cube.productBoundary n)) : motion (0, w) = H w.val := by
    obtain ⟨⟨t,w⟩, ht | ht | hw⟩ := w
    · obtain rfl : t = 0 := ht
      change stitched (0, (0, w)) = H (0, w)
      dsimp only [stitched]
      rw [glueEndcaps_zero]
      exact (H.apply_zero _).symm
    · obtain rfl : t = 1 := ht
      change stitched (0, (1, w)) = H (1, w)
      dsimp only [stitched]
      rw [glueEndcaps_one]
      exact (H.apply_one _).symm
    · change w ∈ Cube.productBoundary n at hw
      change stitched (0, (t, w)) = H (t, w)
      dsimp only [stitched]
      rw [glueEndcaps_of_mem p.val q.val outer houterP houterQ 0 t hw]
      rcases hw with hs | hs
      · obtain ⟨s,z⟩ := w
        obtain rfl : s = 0 := hs
        exact (houterBottom 0 t z).trans (congrArg Subtype.val (hL₀ (t, z)))
      · exact (houterHorn 0 t hs).trans (hK₀ t w)
  obtain ⟨F, _, hF⟩ := exists_boundary_homotopy_extension_product₂ H.toContinuousMap motion hmotion
  let f : C(I × (I × I^Fin n), X.pair.fst) := F.curry 1
  have hf (t : I) (w : I × I^Fin n) (hw : w ∈ Cube.productBoundary n) :
      f (t, w) = outer (1, (t, w)) :=
    (hF 1 ⟨(t, w), Or.inr (Or.inr hw)⟩).trans (glueEndcaps_of_mem p.val q.val outer houterP houterQ 1 t hw)
  refine ⟨{
    toContinuousMap := f
    map_zero_left := fun w ↦ (hF 1 ⟨(0, w), Or.inl rfl⟩).trans (glueEndcaps_zero p.val q.val outer 1 w)
    map_one_left := fun w ↦ (hF 1 ⟨(1, w), Or.inr (Or.inl rfl)⟩).trans (glueEndcaps_one p.val q.val outer 1 w)
    prop' := fun t ↦ ⟨?_, ?_⟩ }⟩
  · intro z
    change f (t, (0, z)) ∈ range X.pair.map
    rw [hf t (0, z) (Or.inl rfl), houterBottom]
    exact (L (1, (t, z))).property
  · intro s z hz
    change f (t, (s, z)) = X.pair.map X.basepoint
    rw [hf t (s, z) (Or.inr hz), houterHorn 1 t hz, hK₁]

/-- Extend a prescribed motion of the horn in the subspace to a homotopy of the full pair.
When the horn ends at the basepoint, the terminal cube is a based relative representative. -/
theorem exists_homotopy_with_prescribed_openBox_motion {X : BasedTopPair.{u}} {n : ℕ}
    (f : C(I × I^Fin n, X.pair.fst))
    (hf : MapsTo f (Cube.productBoundary n) (range X.pair.map))
    (B : C(I × ↥(Cube.openBox n), X.pair.snd))
    (hB₀ : ∀ w : Cube.openBox n, X.pair.map (B (0, w)) = f w.val)
    (hB₁ : ∀ w : Cube.openBox n, B (1, w) = X.basepoint) :
    ∃ p : RelGenLoop (Fin n) X,
      ∃ F : f.HomotopyWith p.val (fun f ↦ MapsTo f (Cube.productBoundary n) (range X.pair.map)),
        ∀ t (w : Cube.openBox n), F (t, w.val) = X.pair.map (B (t, w)) := by
  obtain ⟨D, hD₀, hD⟩ := Cube.exists_productBoundary_homotopy f hf B hB₀
  let E := X.pair.map.hom.comp D
  obtain ⟨H, hH₀, hH⟩ := exists_boundary_homotopy_extension_product f E hD₀
  have hmem (t : I) {w : I × I^Fin n} (hw : w ∈ Cube.productBoundary n) :
      H (t, w) ∈ range X.pair.map := ⟨D (t, ⟨w, hw⟩), (hH t ⟨w, hw⟩).symm⟩
  have hhorn (t : I) (w : Cube.openBox n) : H (t, w.val) = X.pair.map (B (t, w)) :=
    (hH t ⟨w.val, Or.inr w.property⟩).trans (congrArg X.pair.map (hD t w))
  let p := RelGenLoop.mk (H.curry 1) (fun z ↦ hmem 1 (Or.inl rfl : (0, z) ∈ Cube.productBoundary n))
    (fun s z hz ↦ (hhorn 1 ⟨(s, z), hz⟩).trans (congrArg X.pair.map (hB₁ _)))
  let F : f.HomotopyWith p.val (fun f ↦ MapsTo f (Cube.productBoundary n) (range X.pair.map)) :=
    { toContinuousMap := H
      map_zero_left := hH₀
      map_one_left := fun w ↦ by
        change (H.curry 1) w = p.val w
        dsimp only [p]
        exact (RelGenLoop.mk_apply _ _ _ w).symm
      prop' := fun t _ hw ↦ hmem t hw }
  exact ⟨p, F, hhorn⟩

end RelGenLoop
