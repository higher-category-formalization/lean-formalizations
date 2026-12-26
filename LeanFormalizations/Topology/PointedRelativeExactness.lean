/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.BasedRelativeCubes

/-!
# Pointed-set exactness for a based topological pair

The absolute terms are Mathlib's generalized-loop quotients. The relative term is the quotient
of actual relative cubes, with the existing restriction to the free face as its boundary.
The `Option N` coordinates of an absolute cube split into a distinguished direction and the
face with coordinates `N`. Empty `N` gives the degree-one relative term and its degree-zero
boundary.

Adapted from Tau Ceti's [relative homotopy exact sequence](
https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/AlgebraicTopology/Homotopy/Relative/Exact.lean).
-/

public section

open Set
open scoped unitInterval Topology Topology.Homotopy

universe u v

namespace BasedTopPair

variable {N : Type v} (X : BasedTopPair.{u})

/-- The given embedding postcomposed with a generalized loop in the subspace. -/
@[expose] def mapGenLoop (p : Ω^ N X.pair.snd X.basepoint) :
    Ω^ N X.pair.fst (X.pair.map X.basepoint) :=
  ⟨X.pair.map.hom.comp p.val, fun t ht => congrArg X.pair.map (p.property t ht)⟩

@[simp]
theorem mapGenLoop_apply (p : Ω^ N X.pair.snd X.basepoint) (t : I^N) :
    X.mapGenLoop p t = X.pair.map (p t) := rfl

/-- The map induced by the embedding on Mathlib's absolute homotopy set. -/
@[expose] def homotopyMap : HomotopyGroup N X.pair.snd X.basepoint →
    HomotopyGroup N X.pair.fst (X.pair.map X.basepoint) :=
  Quotient.map X.mapGenLoop
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h X.pair.map.hom)

@[simp]
theorem homotopyMap_mk (p : Ω^ N X.pair.snd X.basepoint) :
    X.homotopyMap ⟦p⟧ = ⟦X.mapGenLoop p⟧ := rfl

end BasedTopPair

namespace RelGenLoop

variable {N : Type v} {X : BasedTopPair.{u}}

/-- A relative cube null-homotopes the image of its free face in the ambient space. -/
theorem homotopic_map_boundary_const (p : RelGenLoop N X) :
    GenLoop.Homotopic (X.mapGenLoop (boundary p)) GenLoop.const :=
  ⟨{ toContinuousMap := p.val
     map_zero_left t := (map_boundary_apply p t).symm
     map_one_left t := apply_one p t
     prop' s t ht := by
       change p (s, t) = X.mapGenLoop (boundary p) t
       rw [apply_of_mem_boundary p s ht, BasedTopPair.mapGenLoop_apply, map_boundary_apply,
         apply_of_mem_boundary p 0 ht] }⟩

/-- A generalized loop in the subspace whose image is null-homotopic is the free face of
a relative cube. -/
theorem exists_boundary_eq {p : Ω^ N X.pair.snd X.basepoint}
    (h : GenLoop.Homotopic (X.mapGenLoop p) GenLoop.const) :
    ∃ q : RelGenLoop N X, boundary q = p := by
  obtain ⟨F⟩ := h
  refine ⟨mk F.toContinuousMap (fun t => ⟨p t, (F.apply_zero t).symm⟩) ?_, ?_⟩
  · intro s t hst
    rcases hst with rfl | ht
    · exact F.apply_one t
    · exact (F.eq_fst s ht).trans (congrArg X.pair.map (p.property t ht))
  · ext t
    apply X.pair.isEmbedding_map.injective
    rw [map_boundary_apply]
    exact F.apply_zero t

end RelGenLoop

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- The inclusion sends the boundary of a relative class to the distinguished absolute class. -/
theorem homotopyMap_boundary (a : RelHomotopySet N X) :
    X.homotopyMap a.boundary =
      ⟦(GenLoop.const : Ω^ N X.pair.fst (X.pair.map X.basepoint))⟧ := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [boundary_mk, BasedTopPair.homotopyMap_mk]
  exact Quotient.sound (RelGenLoop.homotopic_map_boundary_const p)

/-- Exactness at the subspace absolute term, including degree zero. -/
theorem mem_range_boundary_iff {b : HomotopyGroup N X.pair.snd X.basepoint} :
    b ∈ range (boundary (X := X)) ↔
      X.homotopyMap b = ⟦(GenLoop.const : Ω^ N X.pair.fst (X.pair.map X.basepoint))⟧ := by
  refine ⟨fun ⟨a, ha⟩ => ha ▸ homotopyMap_boundary a, ?_⟩
  induction b using Quotient.inductionOn with
  | h p =>
    intro h
    obtain ⟨q, hq⟩ := RelGenLoop.exists_boundary_eq (Quotient.exact h)
    exact ⟨mk q, by rw [boundary_mk, hq]⟩

end RelHomotopySet

namespace RelGenLoop

variable {N : Type v} {X : BasedTopPair.{u}}

/-- Split off the `none` coordinate of the absolute cube. -/
@[expose] def splitCube : (I^(Option N)) ≃ₜ I × (I^N) where
  toEquiv := Equiv.piOptionEquivProd
  continuous_toFun :=
    (continuous_apply none).prodMk (continuous_pi fun i => continuous_apply (some i))
  continuous_invFun := continuous_pi fun j => by
    cases j with
    | none => exact continuous_fst
    | some i => exact (continuous_apply i).comp continuous_snd

private theorem mem_option_boundary_iff {y : I^(Option N)} :
    y ∈ Cube.boundary (Option N) ↔
      (y none = 0 ∨ y none = 1) ∨ (fun i => y (some i)) ∈ Cube.boundary N := by
  constructor
  · rintro ⟨_ | i, hi⟩
    exacts [Or.inl hi, Or.inr ⟨i, hi⟩]
  · rintro (h | ⟨i, hi⟩)
    exacts [⟨none, h⟩, ⟨some i, hi⟩]

/-- A point on a face of the split cube lies on the boundary of the absolute cube. -/
theorem splitCube_symm_mem_boundary {s : I} {t : I^N}
    (h : (s = 0 ∨ s = 1) ∨ t ∈ Cube.boundary N) :
    splitCube.symm (s, t) ∈ Cube.boundary (Option N) :=
  mem_option_boundary_iff.mpr h

/-- View an absolute cube as a relative cube with constant free face. -/
@[expose] def ofGenLoop (p : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) : RelGenLoop N X :=
  mk (p.val.comp ⟨(splitCube (N := N)).symm, (splitCube (N := N)).symm.continuous⟩)
    (fun _ => ⟨X.basepoint, (p.property _ (splitCube_symm_mem_boundary (.inl (.inl rfl)))).symm⟩)
    (fun _ _ h => p.property _ (splitCube_symm_mem_boundary
      (h.elim (fun hs => .inl (.inr hs)) .inr)))

@[simp]
theorem ofGenLoop_apply (p : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint))
    (z : I × (I^N)) :
    ofGenLoop p z = p (splitCube.symm z) := rfl

@[simp]
theorem ofGenLoop_const :
    ofGenLoop (GenLoop.const : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) =
      (const : RelGenLoop N X) := by
  apply RelGenLoop.ext
  intro z
  rfl

@[simp]
theorem boundary_ofGenLoop (p : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) :
    boundary (ofGenLoop p) = GenLoop.const := by
  ext t
  apply X.pair.isEmbedding_map.injective
  rw [map_boundary_apply, ofGenLoop_apply, GenLoop.const_apply]
  exact p.property _ (splitCube_symm_mem_boundary (.inl (.inl rfl)))

theorem Homotopic.ofGenLoop {p q : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)}
    (h : GenLoop.Homotopic p q) : Homotopic (ofGenLoop p) (ofGenLoop q) := by
  obtain ⟨F⟩ := h
  refine ⟨{ toContinuousMap := F.toContinuousMap.comp
              ((ContinuousMap.id I).prodMap ⟨(splitCube (N := N)).symm, (splitCube (N := N)).symm.continuous⟩)
            map_zero_left := fun t => F.apply_zero (splitCube.symm t)
            map_one_left := fun t => F.apply_one (splitCube.symm t)
            prop' := fun w => ⟨fun t => ?_, fun s t hst => ?_⟩ }⟩
  · have hb := splitCube_symm_mem_boundary (N := N) (t := t) (.inl (.inl (rfl : (0 : I) = 0)))
    exact ⟨X.basepoint, ((F.eq_fst w hb).trans (p.property _ hb)).symm⟩
  · have hb := splitCube_symm_mem_boundary
      (hst.elim (fun hs => .inl (.inr hs)) .inr)
    exact (F.eq_fst w hb).trans (p.property _ hb)

end RelGenLoop

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- Regard an ambient absolute class as a relative class. -/
@[expose] def ofHomotopyGroup :
    HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint) → RelHomotopySet N X :=
  Quotient.map RelGenLoop.ofGenLoop (fun _ _ h => RelGenLoop.Homotopic.ofGenLoop h)

@[simp]
theorem ofHomotopyGroup_mk (p : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) :
    ofHomotopyGroup ⟦p⟧ = mk (RelGenLoop.ofGenLoop p) := rfl

@[simp]
theorem ofHomotopyGroup_const :
    ofHomotopyGroup ⟦(GenLoop.const : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint))⟧ =
      (default : RelHomotopySet N X) := by
  rw [ofHomotopyGroup_mk, RelGenLoop.ofGenLoop_const]
  rfl

/-- The free face of the image of an absolute class represents the distinguished class. -/
theorem boundary_ofHomotopyGroup
    (a : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint)) :
    boundary (ofHomotopyGroup a) = ⟦(GenLoop.const : Ω^ N X.pair.snd X.basepoint)⟧ := by
  induction a using Quotient.inductionOn with
  | h p => rw [ofHomotopyGroup_mk, boundary_mk, RelGenLoop.boundary_ofGenLoop]

end RelHomotopySet


namespace RelGenLoop

variable {N : Type v} {X : BasedTopPair.{u}}

open unitInterval

section Glue

variable (p : RelGenLoop N X)
  (G : (boundary p : C(I^N, X.pair.snd)).HomotopyRel
    ((GenLoop.const : Ω^ N X.pair.snd X.basepoint).val) (Cube.boundary N))

/-- The relative cube `p` with a null-homotopy `G` of its face glued in front of it: a map
`[-1, 1] × I^N → X` (extended to `ℝ × I^N`), equal to `G` reversed on `[-1, 0]` and to `p` on
`[0, 1]`. -/
private noncomputable def glue : C(ℝ × (I^N), X.pair.fst) where
  toFun y := if y.1 ≤ 0 then X.pair.map (G (projIcc 0 1 zero_le_one (-y.1), y.2))
    else p (projIcc 0 1 zero_le_one y.1, y.2)
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ continuous_fst continuous_const fun y hy => ?_
    · exact X.pair.map.hom.continuous.comp
        (G.continuous.comp ((continuous_projIcc.comp continuous_fst.neg).prodMk continuous_snd))
    · exact (map_continuous (p : C(I × (I^N), X.pair.fst))).comp
        ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
    · rw [hy, neg_zero, projIcc_eq_zero.2 le_rfl, ContinuousMap.HomotopyWith.apply_zero]
      exact map_boundary_apply p y.2

private theorem glue_of_nonpos {r : ℝ} (hr : r ≤ 0) (t : I^N) :
    glue p G (r, t) = X.pair.map (G (projIcc 0 1 zero_le_one (-r), t)) := by
  simp [glue, hr]

private theorem glue_of_pos {r : ℝ} (hr : 0 < r) (t : I^N) :
    glue p G (r, t) = p (projIcc 0 1 zero_le_one r, t) := by
  simp [glue, hr.not_ge]

private theorem glue_coe (s : I) (t : I^N) : glue p G (s, t) = p (s, t) := by
  rcases (unitInterval.nonneg s).eq_or_lt with hs | hs
  · rw [glue_of_nonpos p G hs.ge, ← hs, neg_zero, projIcc_eq_zero.2 le_rfl,
      ContinuousMap.HomotopyWith.apply_zero, GenLoop.coe_coe, map_boundary_apply]
    exact congrArg (fun s => p (s, t)) (Subtype.ext hs)
  · rw [glue_of_pos p G hs, projIcc_val]

private theorem glue_mem_range {r : ℝ} (hr : r ≤ 0) (t : I^N) :
    glue p G (r, t) ∈ range X.pair.map := by
  rw [glue_of_nonpos p G hr]
  exact mem_range_self _

private theorem glue_of_mem_boundary (r : ℝ) {t : I^N} (ht : t ∈ Cube.boundary N) :
    glue p G (r, t) = X.pair.map X.basepoint := by
  rcases le_or_gt r 0 with hr | hr
  · rw [glue_of_nonpos p G hr, G.eq_fst _ ht, (boundary p).2 t ht]
  · rw [glue_of_pos p G hr, apply_of_mem_boundary p _ ht]

private theorem glue_neg_one (t : I^N) : glue p G (-1, t) = X.pair.map X.basepoint := by
  rw [glue_of_nonpos p G (by norm_num), neg_neg, projIcc_eq_one.2 le_rfl,
    ContinuousMap.HomotopyWith.apply_one, GenLoop.coe_coe, GenLoop.const_apply]

private theorem glue_one (t : I^N) : glue p G (1, t) = X.pair.map X.basepoint := by
  rw [glue_of_pos p G one_pos, projIcc_eq_one.2 le_rfl, apply_one]

/-- The absolute cube obtained by gluing the null-homotopy `G` of the face of `p` in front of
`p`, reparametrized to unit length. -/
private noncomputable def glueGenLoop : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint) :=
  ⟨⟨fun y => glue p G ((y none : ℝ) - (1 - y none), fun k => y (some k)), by fun_prop⟩,
    fun y hy => by
    rcases mem_option_boundary_iff.1 hy with (h | h) | h
    · simpa [h] using glue_neg_one p G _
    · simpa [h] using glue_one p G _
    · exact glue_of_mem_boundary p G _ h⟩

/-- Shrinking the glued null-homotopy is a homotopy through relative cubes from `p` to the
absolute cube `glueGenLoop p G`. -/
private theorem homotopic_ofGenLoop_glueGenLoop : Homotopic p (ofGenLoop (glueGenLoop p G)) :=
  ⟨{ toFun y := glue p G ((y.2.1 : ℝ) - y.1 * (1 - y.2.1), y.2.2)
     continuous_toFun := by fun_prop
     map_zero_left y := by
       change glue p G ((y.1 : ℝ) - 0 * (1 - (y.1 : ℝ)), y.2) = p y
       simpa only [zero_mul, sub_zero] using glue_coe p G y.1 y.2
     map_one_left y := by
       change glue p G ((y.1 : ℝ) - 1 * (1 - (y.1 : ℝ)), y.2) =
           glue p G ((y.1 : ℝ) - (1 - (y.1 : ℝ)), y.2)
       rw [one_mul]
     prop' w := by
       refine ⟨fun t => glue_mem_range p G (by simpa using unitInterval.nonneg w) t, fun s t hst => ?_⟩
       rcases hst with rfl | ht
       · simpa using glue_one p G t
       · exact glue_of_mem_boundary p G _ ht }⟩

end Glue

/-- If the face of a relative cube is null-homotopic in `A`, the cube is homotopic through
relative cubes to an absolute cube. -/
theorem exists_homotopic_ofGenLoop {p : RelGenLoop N X}
    (h : GenLoop.Homotopic (boundary p) GenLoop.const) :
    ∃ γ, Homotopic p (ofGenLoop γ) :=
  let ⟨G⟩ := h
  ⟨glueGenLoop p G, homotopic_ofGenLoop_glueGenLoop p G⟩

end RelGenLoop

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- Exactness at the relative term, including the relative set in degree one. -/
theorem mem_range_ofHomotopyGroup_iff {a : RelHomotopySet N X} :
    a ∈ range ofHomotopyGroup ↔
      boundary a = ⟦(GenLoop.const : Ω^ N X.pair.snd X.basepoint)⟧ := by
  refine ⟨fun ⟨b, hb⟩ => hb ▸ boundary_ofHomotopyGroup b, ?_⟩
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [boundary_mk]
  intro h
  obtain ⟨q, hq⟩ := RelGenLoop.exists_homotopic_ofGenLoop (Quotient.exact h)
  exact ⟨⟦q⟧, (mk_eq_mk.2 hq).symm⟩

end RelHomotopySet

namespace RelGenLoop

variable {N : Type v} {X : BasedTopPair.{u}}

/-- If the entire relative cube lies in the subspace, sliding its free face to the opposite
face gives a null-homotopy through relative cubes. -/
private theorem homotopic_const_of_range (p : RelGenLoop N X)
    (hp : ∀ z, p z ∈ range X.pair.map) : Homotopic p const := by
  let reparam : C(I × (I × I^N), I × (I^N)) :=
    ⟨fun z => (Set.Icc.convexComb z.2.1 1 z.1, z.2.2), by fun_prop⟩
  refine ⟨{ toContinuousMap := p.val.comp reparam
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_
            prop' := fun w => ⟨fun t => hp (Set.Icc.convexComb 0 1 w, t), fun s t h => ?_⟩ }⟩
  · change p (Set.Icc.convexComb z.1 1 0, z.2) = p z
    rw [Set.Icc.convexComb_zero]
  · change p (Set.Icc.convexComb z.1 1 1, z.2) = X.pair.map X.basepoint
    rw [Set.Icc.convexComb_one, apply_one]
  · change p (Set.Icc.convexComb s 1 w, t) = X.pair.map X.basepoint
    rcases h with rfl | ht
    · rw [Set.Icc.convexComb_eq, apply_one]
    · exact apply_of_mem_boundary p _ ht

private theorem ofGenLoop_map_homotopic_const (p : Ω^ (Option N) X.pair.snd X.basepoint) :
    Homotopic (ofGenLoop (X.mapGenLoop p)) const :=
  homotopic_const_of_range _ (fun z => ⟨p (splitCube.symm z), rfl⟩)

open unitInterval

/-- Sweep horizontal segments to vertical ones in the square of homotopy time and the first
cube coordinate, keeping the far endpoint on one of the two outer faces. -/
private noncomputable def sweep (w s : I) : I × I :=
  (projIcc 0 1 zero_le_one (min 1 (2 * (w : ℝ)) * s),
    projIcc 0 1 zero_le_one (min 1 (2 * (1 - (w : ℝ))) * s))

private theorem continuous_sweep : Continuous fun z : I × I => sweep z.1 z.2 := by
  unfold sweep
  fun_prop

private theorem sweep_zero (s : I) : sweep 0 s = (0, s) := by
  ext <;> simp [sweep]

private theorem sweep_one (s : I) : sweep 1 s = (s, 0) := by
  ext <;> simp [sweep]

private theorem sweep_at_zero (w : I) : sweep w 0 = (0, 0) := by
  ext <;> simp [sweep]

private theorem sweep_at_one (w : I) : (sweep w 1).1 = 1 ∨ (sweep w 1).2 = 1 := by
  simp only [sweep, Set.Icc.coe_one, mul_one, projIcc_eq_one]
  rcases le_total (w : ℝ) (1 / 2) with hw | hw
  · exact Or.inr (le_min le_rfl (by linarith))
  · exact Or.inl (le_min le_rfl (by linarith))

/-- A null-homotopy through relative cubes of an ambient absolute cube sweeps out a cube
in the subspace, homotopic to the initial absolute cube with every face fixed. -/
theorem exists_homotopic_map_of_homotopic_const
    {p : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)}
    (h : Homotopic (ofGenLoop p) const) :
    ∃ q : Ω^ (Option N) X.pair.snd X.basepoint, GenLoop.Homotopic p (X.mapGenLoop q) := by
  obtain ⟨F⟩ := h
  let a : C(I^(Option N), X.pair.fst) :=
    ⟨fun y => F (y none, (0, fun i => y (some i))), by fun_prop⟩
  have ha (y : I^(Option N)) : a y ∈ range X.pair.map := (F.prop (y none)).1 _
  have hstart (y : I^(Option N)) : F (0, splitCube y) = p y := by
    rw [F.apply_zero]
    change ofGenLoop p (splitCube y) = p y
    rw [ofGenLoop_apply, Homeomorph.symm_apply_apply]
  let swept : I × (I^(Option N)) → I × I := fun z => sweep z.1 (z.2 none)
  have hswept : Continuous swept := continuous_sweep.comp
    (continuous_fst.prodMk ((continuous_apply none).comp continuous_snd))
  have H : p.val.HomotopicRel a (Cube.boundary (Option N)) := by
    refine ⟨{ toFun z := F ((swept z).1, ((swept z).2, fun i => z.2 (some i)))
              continuous_toFun := F.continuous.comp ((continuous_fst.comp hswept).prodMk
                ((continuous_snd.comp hswept).prodMk (by fun_prop)))
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_
              prop' := fun w y hy => ?_ }⟩
    · change F ((sweep 0 (y none)).1, ((sweep 0 (y none)).2, fun i => y (some i))) = p y
      rw [sweep_zero]
      exact hstart y
    · change F ((sweep 1 (y none)).1, ((sweep 1 (y none)).2, fun i => y (some i))) = a y
      rw [sweep_one]
      rfl
    · change F ((sweep w (y none)).1, ((sweep w (y none)).2, fun i => y (some i))) = p y
      rcases mem_option_boundary_iff.mp hy with (h0 | h1) | ht
      · rw [h0, sweep_at_zero]
        simpa only [show splitCube y = (y none, fun i => y (some i)) from rfl, h0] using hstart y
      · apply Eq.trans _ (p.property _ hy).symm
        rw [h1]
        rcases sweep_at_one w with hu | hs
        · rw [hu, F.apply_one]
          rfl
        · rw [hs]
          exact (F.prop _).2 _ _ (.inl rfl)
      · exact ((F.prop _).2 _ _ (.inr ht)).trans (p.property _ hy).symm
  let q : Ω^ (Option N) X.pair.snd X.basepoint :=
    ⟨X.pair.liftContinuousMap a ha, fun y hy => X.pair.isEmbedding_map.injective <| by
      rw [TopPair.map_liftContinuousMap_apply, ← H.fst_eq_snd hy]
      exact p.property _ hy⟩
  refine ⟨q, ?_⟩
  suffices he : a = (X.mapGenLoop q).val by
    change p.val.HomotopicRel (X.mapGenLoop q).val (Cube.boundary (Option N))
    exact he ▸ H
  ext y
  exact (X.pair.map_liftContinuousMap_apply a ha y).symm

end RelGenLoop

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- An absolute class from the subspace is trivial as a relative class. -/
theorem ofHomotopyGroup_homotopyMap (b : HomotopyGroup (Option N) X.pair.snd X.basepoint) :
    ofHomotopyGroup (X.homotopyMap b) = (default : RelHomotopySet N X) := by
  induction b using Quotient.inductionOn with
  | h p =>
    rw [BasedTopPair.homotopyMap_mk, ofHomotopyGroup_mk]
    exact mk_eq_mk.2 (RelGenLoop.ofGenLoop_map_homotopic_const p)

/-- Exactness at the ambient absolute term. -/
theorem mem_range_homotopyMap_iff
    {a : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint)} :
    a ∈ range X.homotopyMap ↔ ofHomotopyGroup a = (default : RelHomotopySet N X) := by
  refine ⟨fun ⟨b, hb⟩ => hb ▸ ofHomotopyGroup_homotopyMap b, ?_⟩
  induction a using Quotient.inductionOn with
  | h p =>
    intro h
    rw [ofHomotopyGroup_mk] at h
    obtain ⟨q, hq⟩ := RelGenLoop.exists_homotopic_map_of_homotopic_const (mk_eq_mk.1 h)
    exact ⟨⟦q⟧, (Quotient.sound hq).symm⟩

end RelHomotopySet

namespace BasedTopPair

variable (X : BasedTopPair.{u})

private theorem mapGenLoop_transAt {N : Type v} [DecidableEq N] (i : N)
    (p q : Ω^ N X.pair.snd X.basepoint) :
    X.mapGenLoop (GenLoop.transAt i p q) =
      GenLoop.transAt i (X.mapGenLoop p) (X.mapGenLoop q) := by
  apply GenLoop.ext
  intro t
  simp only [mapGenLoop_apply, GenLoop.transAt, GenLoop.coe_copy]
  split <;> rfl

/-- The inclusion induces a homomorphism in each positive degree, with the same map on
the generalized-loop quotient. -/
@[expose] def homotopyMapMonoidHom (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) X.pair.snd X.basepoint →*
      HomotopyGroup (Fin (n + 1)) X.pair.fst (X.pair.map X.basepoint) where
  toFun := X.homotopyMap
  map_one' := rfl
  map_mul' := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h p q =>
      let i : Fin (n + 1) := 0
      refine (congrArg X.homotopyMap (HomotopyGroup.mul_spec (i := i) (p := p) (q := q))).trans ?_
      refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i)
        (p := X.mapGenLoop p) (q := X.mapGenLoop q)).symm
      exact congrArg (fun r : Ω^ (Fin (n + 1)) X.pair.fst (X.pair.map X.basepoint) =>
        (⟦r⟧ : HomotopyGroup (Fin (n + 1)) X.pair.fst (X.pair.map X.basepoint)))
        (X.mapGenLoop_transAt i q p)

end BasedTopPair

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- The relative pointed set is trivial if the subspace map is injective in the
boundary degree and surjective in the next degree. -/
theorem subsingleton_of_injective_of_surjective
    (hinj : Function.Injective (X.homotopyMap (N := N)))
    (hsurj : Function.Surjective (X.homotopyMap (N := Option N))) :
    Subsingleton (RelHomotopySet N X) := by
  suffices h : ∀ a : RelHomotopySet N X, a = default from
    ⟨fun a b => (h a).trans (h b).symm⟩
  intro a
  have hb : boundary a = ⟦(GenLoop.const : Ω^ N X.pair.snd X.basepoint)⟧ :=
    hinj (homotopyMap_boundary a)
  obtain ⟨b, rfl⟩ := mem_range_ofHomotopyGroup_iff.mpr hb
  obtain ⟨c, rfl⟩ := hsurj b
  exact ofHomotopyGroup_homotopyMap c

private def reindexGenLoop {M N : Type*} {T : Type*} [TopologicalSpace T] {x : T}
    (e : M ≃ N) (p : Ω^ M T x) : Ω^ N T x :=
  ⟨p.val.comp ⟨fun t i => t (e i), continuous_pi fun i => continuous_apply (e i)⟩,
    fun t ⟨i, hi⟩ => p.property _ ⟨e.symm i, by simpa using hi⟩⟩

private theorem reindexGenLoop_homotopic {M N : Type*} {T : Type*} [TopologicalSpace T] {x : T}
    (e : M ≃ N) {p q : Ω^ M T x} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (reindexGenLoop e p) (reindexGenLoop e q) := by
  obtain ⟨F⟩ := h
  refine ⟨{ toFun z := F (z.1, fun i => z.2 (e i))
            continuous_toFun := F.continuous.comp (continuous_fst.prodMk
              (continuous_pi fun i => (continuous_apply (e i)).comp continuous_snd))
            map_zero_left := fun t => F.apply_zero _
            map_one_left := fun t => F.apply_one _
            prop' := fun w t ⟨i, hi⟩ => F.eq_fst w ⟨e.symm i, by simpa using hi⟩ }⟩

private def reindexAbsolute {M N : Type*} {T : Type*} [TopologicalSpace T] {x : T}
    (e : M ≃ N) : HomotopyGroup M T x ≃ HomotopyGroup N T x where
  toFun := Quotient.map (reindexGenLoop e) (fun _ _ h => reindexGenLoop_homotopic e h)
  invFun := Quotient.map (reindexGenLoop e.symm) (fun _ _ h => reindexGenLoop_homotopic e.symm h)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h p =>
      apply congrArg (Quotient.mk _)
      apply GenLoop.ext
      intro t
      change p (fun i => t (e.symm (e i))) = p t
      simp
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h p =>
      apply congrArg (Quotient.mk _)
      apply GenLoop.ext
      intro t
      change p (fun i => t (e (e.symm i))) = p t
      simp

private theorem reindexAbsolute_homotopyMap {M N : Type*} (e : M ≃ N)
    (b : HomotopyGroup M X.pair.snd X.basepoint) :
    reindexAbsolute e (X.homotopyMap b) = X.homotopyMap (reindexAbsolute e b) := by
  induction b using Quotient.inductionOn with
  | h p => rfl

/-- Vanishing of the relative terms in degrees `n + 1` and `n + 2` gives bijectivity of
the subspace map on Mathlib's absolute homotopy groups in degree `n + 1`. -/
theorem bijective_homotopyMap_of_subsingleton (n : ℕ)
    (h₀ : Subsingleton (RelHomotopySet (Fin n) X))
    (h₁ : Subsingleton (RelHomotopySet (Fin (n + 1)) X)) :
    Function.Bijective (X.homotopyMap (N := Fin (n + 1))) := by
  constructor
  · change Function.Injective (X.homotopyMapMonoidHom n)
    apply (injective_iff_map_eq_one _).2
    intro b hb
    change X.homotopyMap b = ⟦GenLoop.const⟧ at hb
    obtain ⟨a, ha⟩ := mem_range_boundary_iff.mpr hb
    change b = ⟦GenLoop.const⟧
    rw [← ha, h₁.elim a default, boundary_default]
  · intro a
    let e := finSuccEquiv n
    let a' := reindexAbsolute e a
    have h : ofHomotopyGroup a' = (default : RelHomotopySet (Fin n) X) := h₀.elim _ _
    obtain ⟨b, hb⟩ := mem_range_homotopyMap_iff.mpr h
    refine ⟨reindexAbsolute e.symm b, ?_⟩
    rw [← reindexAbsolute_homotopyMap, hb]
    exact (reindexAbsolute e).left_inv a

end RelHomotopySet
