/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.BasedRelativeCubeGroup
public import LeanFormalizations.Topology.RelativeCubeIntegralClass
public import LeanFormalizations.Topology.RelativeCubeSlabHomology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cube pair for relative concatenation

The concatenation with a constant middle slab factors through the cube relative to the
union of its boundary and that slab. The two outer restrictions are actual maps from
the original full-boundary pair to this enlarged pair.

Adapted from the Tau Ceti contributors' [pinch proof](
https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Basic.lean)
and [relative concatenation calculation](
https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Homotopy/Relative/Hurewicz.lean).
-/

public section

open CategoryTheory
open TopPair (toSSetPair)
open scoped unitInterval Topology

universe w

namespace RelGenLoop

variable {n : ℕ} {X : BasedTopPair.{w}}

private noncomputable def transWithSlab (i : Fin n) (p q : RelGenLoop (Fin n) X) :
    RelGenLoop (Fin n) X :=
  transAt i (transAt i p const) q

private theorem transWithSlab_apply_slab (i : Fin n) (p q : RelGenLoop (Fin n) X) (s : I)
    {t : I^(Fin n)} (h₁ : (1 / 4 : ℝ) ≤ t i) (h₂ : (t i : ℝ) ≤ 1 / 2) :
    transWithSlab i p q (s, t) = X.pair.map X.basepoint := by
  have h₂' : (Set.projIcc 0 1 zero_le_one (2 * (t i : ℝ)) : ℝ) = 2 * t i :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
  rw [transWithSlab, transAt_apply, ite_eq_left h₂, transAt_apply, Function.update_self, h₂']
  split_ifs with h
  · refine apply_of_mem_boundary p s ⟨i, Or.inr ?_⟩
    rw [Function.update_self, show 2 * (2 * (t i : ℝ)) = 1 by linarith]
    exact Subtype.ext (congrArg Subtype.val (Set.projIcc_right (h := zero_le_one' ℝ)))
  · exact const_apply _

private theorem transWithSlab_apply_quarter (i : Fin n) (p q : RelGenLoop (Fin n) X) (s : I)
    (t : I^(Fin n)) :
    transWithSlab i p q (s, Function.update t i (Set.projIcc 0 1 zero_le_one (t i / 4))) =
      p (s, t) := by
  have ht := (t i).property
  have h₁ : (t i / 4 : ℝ) ∈ Set.Icc 0 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₂ : (2 * (t i / 4) : ℝ) ∈ Set.Icc 0 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₃ : (2 * (2 * (t i / 4)) : ℝ) = t i := by ring
  have hc₁ : (t i / 4 : ℝ) ≤ 1 / 2 := by linarith [ht.2]
  have hc₂ : (2 * (t i / 4) : ℝ) ≤ 1 / 2 := by linarith [ht.2]
  simp only [transWithSlab, transAt_apply, Function.update_self, Function.update_idem,
    Set.projIcc_of_mem _ h₁, Set.projIcc_of_mem _ h₂, h₃, Set.projIcc_val,
    Function.update_eq_self, hc₁, hc₂, ↓reduceIte]

private theorem transWithSlab_apply_upperHalf (i : Fin n) (p q : RelGenLoop (Fin n) X) (s : I)
    (t : I^(Fin n)) :
    transWithSlab i p q (s, Function.update t i (Set.projIcc 0 1 zero_le_one ((t i + 1) / 2))) =
      q (s, t) := by
  have ht := (t i).property
  have h₁ : ((t i + 1) / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₂ : (2 * ((t i + 1) / 2) : ℝ) = t i + 1 := by ring
  simp only [transWithSlab, transAt_apply, Function.update_self, Function.update_idem,
    Set.projIcc_of_mem _ h₁, h₂, add_sub_cancel_right, Set.projIcc_val, Function.update_eq_self]
  rcases ht.1.eq_or_lt with h₀ | h₀
  · have hz : t i = 0 := Subtype.ext h₀.symm
    have hc : ¬(1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hz, Set.Icc.coe_zero, zero_add, Set.projIcc_right, le_refl, hc,
      ↓reduceIte, apply_of_mem_boundary q s ⟨i, Or.inl hz⟩, const_apply]
  · have hc : ¬((t i + 1 : ℝ) / 2) ≤ 1 / 2 := by linarith
    simp only [hc, ↓reduceIte]

private noncomputable def transWithSlabPairHom (i : Fin n) (p q : RelGenLoop (Fin n) X) :
    Cube.slabPair.{w} i.succ ⟶ X.pair := by
  let f := cubeMap (transWithSlab i p q)
  let A := Cube.slabPair.{w} i.succ
  have hf (z : A.snd) : f z.val ∈ Set.range X.pair.map := by
    rcases z.property with h | ⟨h₁, h₂⟩
    · exact apply_mem_range_of_mem_fullBoundary (transWithSlab i p q) h
    · change transWithSlab i p q (z.val.down 0, Fin.tail z.val.down) ∈ Set.range X.pair.map
      rw [transWithSlab_apply_slab i p q _ h₁ h₂]
      exact Set.mem_range_self _
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom (X.pair.liftContinuousMap (f.comp (A.map).hom) hf))
    (by ext z; exact X.pair.map_liftContinuousMap_apply _ _ z)

private theorem toSlabPair_transWithSlabPairHom (i : Fin n) (p q : RelGenLoop (Fin n) X) :
    Cube.toSlabPair i.succ ≫ transWithSlabPairHom i p q =
      toCubeBoundaryPairHom (transWithSlab i p q) := by
  apply TopPair.hom_ext_fst
  ext z
  change TopPair.Hom.fst (transWithSlabPairHom i p q) (TopPair.Hom.fst (Cube.toSlabPair i.succ) z) = _
  rw [Cube.toSlabPair_fst_apply]
  rfl

private theorem quarterToSlabPair_transWithSlabPairHom (i : Fin n) (p q : RelGenLoop (Fin n) X) :
    Cube.quarterToSlabPair i.succ ≫ transWithSlabPairHom i p q = toCubeBoundaryPairHom p := by
  apply TopPair.hom_ext_fst
  ext z
  change TopPair.Hom.fst (transWithSlabPairHom i p q)
    (TopPair.Hom.fst (Cube.quarterToSlabPair i.succ) z) = _
  rw [Cube.quarterToSlabPair_fst_apply]
  let v : I := Set.projIcc 0 1 zero_le_one ((z.down i.succ : ℝ) / 4)
  change transWithSlab i p q
    (Function.update z.down i.succ v 0, Fin.tail (Function.update z.down i.succ v)) =
      p (z.down 0, Fin.tail z.down)
  rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
  exact transWithSlab_apply_quarter i p q _ _

private theorem upperHalfToSlabPair_transWithSlabPairHom (i : Fin n) (p q : RelGenLoop (Fin n) X) :
    Cube.upperHalfToSlabPair i.succ ≫ transWithSlabPairHom i p q = toCubeBoundaryPairHom q := by
  apply TopPair.hom_ext_fst
  ext z
  change TopPair.Hom.fst (transWithSlabPairHom i p q)
    (TopPair.Hom.fst (Cube.upperHalfToSlabPair i.succ) z) = _
  rw [Cube.upperHalfToSlabPair_fst_apply]
  let v : I := Set.projIcc 0 1 zero_le_one (((z.down i.succ : ℝ) + 1) / 2)
  change transWithSlab i p q
    (Function.update z.down i.succ v 0, Fin.tail (Function.update z.down i.succ v)) =
      q (z.down 0, Fin.tail z.down)
  rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
  exact transWithSlab_apply_upperHalf i p q _ _

end RelGenLoop

namespace RelHomotopySet

variable {n : ℕ} {X : BasedTopPair.{w}}

/-- A cube with image contained in the subspace has zero relative integral class. -/
theorem integralHomologyClass_mk_eq_zero_of_mem_range
    (z : (toSSetPair.obj (Cube.boundaryPair.{w} (n + 1))).homology (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1))
    (p : RelGenLoop (Fin n) X) (hp : ∀ t, p t ∈ Set.range X.pair.map) :
    integralHomologyClass z (mk p) = 0 := by
  let f := RelGenLoop.toCubeBoundaryPairHom p
  let l := X.pair.liftContinuousMap (RelGenLoop.cubeMap p)
    (fun t => hp (Cube.splitFirst n t))
  have hl : TopCat.ofHom l ≫ X.pair.map = TopPair.Hom.fst f := by
    ext t
    exact X.pair.map_liftContinuousMap_apply _ _ t
  rw [integralHomologyClass_mk,
    TopPair.integralHomologyMap_eq_zero_of_factor f (TopCat.ofHom l) hl]
  rfl

variable (z : (toSSetPair.obj (Cube.boundaryPair.{w} (n + 2))).homology (C := AddCommGrpCat.{w})
  (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2))

/-- The universal pinch equation implies additivity on the actual quotient. -/
theorem integralHomologyClass_mul_of_pinch
    (hpinch : Cube.integralPinchClass (0 : Fin (n + 1)).succ z)
    (a b : RelHomotopySet (Fin (n + 1)) X) :
    integralHomologyClass z (a * b) = integralHomologyClass z a + integralHomologyClass z b := by
  obtain ⟨q, rfl⟩ := mk_surjective a
  obtain ⟨p, rfl⟩ := mk_surjective b
  let i : Fin (n + 1) := 0
  have hclass : mk (RelGenLoop.transWithSlab i p q) = mk q * mk p := by
    rw [RelGenLoop.transWithSlab, ← mul_spec, ← mul_spec, ← one_def, one_mul]
  rw [← hclass, integralHomologyClass_mk, integralHomologyClass_mk, integralHomologyClass_mk]
  rw [← RelGenLoop.toSlabPair_transWithSlabPairHom i p q,
    ← RelGenLoop.upperHalfToSlabPair_transWithSlabPairHom i p q,
    ← RelGenLoop.quarterToSlabPair_transWithSlabPairHom i p q]
  simp only [Functor.map_comp, SSetPair.homologyMap_comp, ConcreteCategory.comp_apply]
  change SSetPair.homologyMap (toSSetPair.map (RelGenLoop.transWithSlabPairHom i p q))
      (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2) (SSetPair.homologyMap (toSSetPair.map (Cube.toSlabPair i.succ))
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2) z) = _
  have h :
      SSetPair.homologyMap (toSSetPair.map (Cube.toSlabPair i.succ))
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2) z =
      SSetPair.homologyMap (toSSetPair.map (Cube.quarterToSlabPair i.succ))
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2) z +
      SSetPair.homologyMap (toSSetPair.map (Cube.upperHalfToSlabPair i.succ))
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2) z := hpinch
  rw [h, map_add]
  exact add_comm _ _

/-- The integral class map as an additive homomorphism, given the universal pinch equation. -/
@[expose] noncomputable def integralHomologyClassAddHomOfPinch
    (hpinch : Cube.integralPinchClass (0 : Fin (n + 1)).succ z) :
    Additive (RelHomotopySet (Fin (n + 1)) X) →+
      (toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{w})
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2) where
  toFun a := integralHomologyClass z a.toMul
  map_zero' := by
    change integralHomologyClass z (1 : RelHomotopySet (Fin (n + 1)) X) = 0
    rw [one_def]
    exact integralHomologyClass_mk_eq_zero_of_mem_range z RelGenLoop.const
      (fun _ => Set.mem_range_self _)
  map_add' a b := integralHomologyClass_mul_of_pinch z hpinch a.toMul b.toMul

@[simp]
theorem integralHomologyClassAddHomOfPinch_apply
    (hpinch : Cube.integralPinchClass (0 : Fin (n + 1)).succ z)
    (a : Additive (RelHomotopySet (Fin (n + 1)) X)) :
    integralHomologyClassAddHomOfPinch z hpinch a = integralHomologyClass z a.toMul :=
  rfl

/-- The cycle-span hypothesis and the pinch equation give a cube for every homology class. -/
theorem exists_mk_integralHomologyClass_eq_of_pinch_of_cycles_mem_span
    (hpinch : Cube.integralPinchClass (0 : Fin (n + 1)).succ z)
    (hgenerate : ∀ c : ((toSSetPair.obj X.pair).chainComplex (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ))).cycles (n + 2),
      ((toSSetPair.obj X.pair).chainComplex (C := AddCommGrpCat.{w})
        (AddCommGrpCat.of (ULift.{w} ℤ))).homologyπ (n + 2) c ∈
        Submodule.span ℤ
          (Set.range fun p : RelGenLoop (Fin (n + 1)) X => integralHomologyClass z (mk p)))
    (x : (toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 2)) :
    ∃ p : RelGenLoop (Fin (n + 1)) X, integralHomologyClass z (mk p) = x := by
  let f := integralHomologyClassAddHomOfPinch (X := X) z hpinch
  apply exists_mk_integralHomologyClass_eq_of_cycles_mem_span z ?_ ?_ ?_ hgenerate x
  · exact ⟨1, f.map_zero⟩
  · intro a b
    exact ⟨a * b, f.map_add (Additive.ofMul a) (Additive.ofMul b)⟩
  · intro a
    exact ⟨a⁻¹, f.map_neg (Additive.ofMul a)⟩

end RelHomotopySet

end

open CategoryTheory
open TopPair (toSSetPair)
open scoped unitInterval Topology

namespace RelativeCubePinchTests

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The upper restriction moves the origin to the middle of the pinched coordinate.
The same pair maps give the integral formula on representatives. -/
example {X : BasedTopPair.{w}}
    (z : (toSSetPair.obj (Cube.boundaryPair.{w} 2)).homology (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ)) 2)
    (hpinch : Cube.integralPinchClass (1 : Fin 2) z) (p q : RelGenLoop (Fin 1) X) :
    (TopPair.Hom.fst (Cube.upperHalfToSlabPair.{w} (1 : Fin 2))
      (ULift.up (fun _ => 0))).down 1 = half ∧
    RelHomotopySet.integralHomologyClass z (RelHomotopySet.mk p * RelHomotopySet.mk q) =
      SSetPair.homologyMap (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p))
        (AddCommGrpCat.of (ULift.{w} ℤ)) 2 z +
      SSetPair.homologyMap (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom q))
        (AddCommGrpCat.of (ULift.{w} ℤ)) 2 z := by
  constructor
  · let t : (Cube.boundaryPair.{w} 2).fst := ULift.up (fun _ => 0)
    change (TopPair.Hom.fst (Cube.upperHalfToSlabPair.{w} (1 : Fin 2)) t).down 1 = half
    rw [Cube.upperHalfToSlabPair_fst_apply]
    change Function.update (fun _ : Fin 2 => (0 : I)) 1
      (Set.projIcc 0 1 zero_le_one ((0 + 1) / 2 : ℝ)) 1 = half
    rw [Function.update_self, zero_add, Set.projIcc_of_mem _
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩)]
    rfl
  · rw [RelHomotopySet.integralHomologyClass_mul_of_pinch z hpinch,
      RelHomotopySet.integralHomologyClass_mk, RelHomotopySet.integralHomologyClass_mk]

end RelativeCubePinchTests
