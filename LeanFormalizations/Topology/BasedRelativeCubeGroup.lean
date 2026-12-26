/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.BasedRelativeCubes
import Mathlib.Tactic.NormNum

/-!
# The group of based relative cube classes

Currying the distinguished coordinate identifies relative cubes with based cubes in the
space of paths from the subspace to the basepoint. Passing to homotopy classes transports
Mathlib's group structure in degrees at least two.

Adapted from the Tau Ceti contributors' [relative group construction](
https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Homotopy/Relative/Group.lean).
Here the equivalence on homotopy classes is built directly from currying and evaluating homotopies.
-/

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy

universe u v

namespace BasedTopPair

/-- The paths starting in the subspace and ending at the image of the basepoint. -/
def pathSpace (X : BasedTopPair.{u}) : Set C(I, X.pair.fst) :=
  {c | c 0 ∈ Set.range X.pair.map ∧ c 1 = X.pair.map X.basepoint}

/-- The constant path at the image of the basepoint. -/
def pathSpaceBase (X : BasedTopPair.{u}) : X.pathSpace :=
  ⟨ContinuousMap.const _ (X.pair.map X.basepoint), Set.mem_range_self _, rfl⟩

end BasedTopPair

namespace RelGenLoop

variable {N : Type v} {X : BasedTopPair.{u}}

/-- Currying the distinguished coordinate of a relative cube yields a based cube of paths. -/
def pathSpaceEquiv : RelGenLoop N X ≃ Ω^ N X.pathSpace X.pathSpaceBase where
  toFun p := by
    let f : C((I^N) × I, X.pair.fst) := ⟨fun z => p (z.2, z.1),
      p.val.continuous.comp continuous_swap⟩
    exact ⟨⟨fun t => ⟨f.curry t, apply_zero_mem_range p t, apply_one p t⟩,
      f.curry.continuous.subtype_mk _⟩, fun t ht =>
        Subtype.ext (ContinuousMap.ext fun s => apply_of_mem_boundary p s ht)⟩
  invFun q := by
    have hq : Continuous fun z : I × (I^N) => ((q z.2).val, z.1) :=
      ((q.val.continuous.subtype_val).comp continuous_snd).prodMk continuous_fst
    refine mk ⟨fun z => (q z.2).val z.1, continuous_eval.comp hq⟩
      (fun t => (q t).property.1) ?_
    intro s t h
    rcases h with rfl | ht
    · exact (q t).property.2
    · exact congrArg (fun c : X.pathSpace => c.val s) (GenLoop.boundary q t ht)
  left_inv p := RelGenLoop.ext fun _ => rfl
  right_inv q := GenLoop.ext _ _ fun t => Subtype.ext (ContinuousMap.ext fun s => rfl)

@[simp]
theorem pathSpaceEquiv_apply (p : RelGenLoop N X) (t : I^N) (s : I) :
    (pathSpaceEquiv p t).val s = p (s, t) :=
  rfl

@[simp]
theorem pathSpaceEquiv_symm_apply (q : Ω^ N X.pathSpace X.pathSpaceBase) (s : I) (t : I^N) :
    pathSpaceEquiv.symm q (s, t) = (q t).val s :=
  rfl

@[simp]
theorem pathSpaceEquiv_const : pathSpaceEquiv (const : RelGenLoop N X) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)

/-- Currying and evaluating homotopies preserve the relative face conditions. -/
theorem homotopic_pathSpaceEquiv_iff {p q : RelGenLoop N X} :
    GenLoop.Homotopic (pathSpaceEquiv p) (pathSpaceEquiv q) ↔ RelGenLoop.Homotopic p q := by
  constructor
  · rintro ⟨F⟩
    have hF : Continuous fun z : I × (I × (I^N)) => ((F (z.1, z.2.2)).val, z.2.1) :=
      (F.continuous.subtype_val.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
          (continuous_fst.comp continuous_snd)
    refine ⟨{ toFun := fun z => (F (z.1, z.2.2)).val z.2.1
              continuous_toFun := continuous_eval.comp hF
              map_zero_left := fun z => ?_
              map_one_left := fun z => ?_
              prop' := fun r => ⟨fun t => (F (r, t)).property.1, fun s t h => ?_⟩ }⟩
    · exact congrArg (fun c : X.pathSpace => c.val z.1) (F.apply_zero z.2)
    · exact congrArg (fun c : X.pathSpace => c.val z.1) (F.apply_one z.2)
    · rcases h with rfl | ht
      · exact (F (r, t)).property.2
      · exact (congrArg (fun c : X.pathSpace => c.val s) (F.eq_fst r ht)).trans
          (apply_of_mem_boundary p s ht)
  · rintro ⟨F⟩
    let f : C((I × (I^N)) × I, X.pair.fst) :=
      ⟨fun z => F (z.1.1, (z.2, z.1.2)), F.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))⟩
    refine ⟨{ toFun := fun z => ⟨f.curry z, (F.prop z.1).1 z.2,
                  (F.prop z.1).2 1 z.2 (Or.inl rfl)⟩
              continuous_toFun := f.curry.continuous.subtype_mk _
              map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun s => F.apply_zero (s, t))
              map_one_left := fun t => Subtype.ext (ContinuousMap.ext fun s => F.apply_one (s, t))
              prop' := fun r t ht => Subtype.ext (ContinuousMap.ext fun s => ?_) }⟩
    exact ((F.prop r).2 s t (Or.inr ht)).trans (apply_of_mem_boundary p s ht).symm

variable [DecidableEq N]

/-- Concatenation of relative cubes along a nondistinguished coordinate. -/
noncomputable def transAt (i : N) (p q : RelGenLoop N X) : RelGenLoop N X :=
  pathSpaceEquiv.symm (GenLoop.transAt i (pathSpaceEquiv p) (pathSpaceEquiv q))

theorem transAt_apply (i : N) (p q : RelGenLoop N X) (s : I) (t : I^N) :
    transAt i p q (s, t) = if (t i : ℝ) ≤ 1 / 2
      then p (s, Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)))
      else q (s, Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1))) := by
  rw [transAt, pathSpaceEquiv_symm_apply, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- Reversal of a relative cube along a nondistinguished coordinate. -/
noncomputable def symmAt (i : N) (p : RelGenLoop N X) : RelGenLoop N X :=
  pathSpaceEquiv.symm (GenLoop.symmAt i (pathSpaceEquiv p))

theorem symmAt_apply (i : N) (p : RelGenLoop N X) (s : I) (t : I^N) :
    symmAt i p (s, t) = p (s, fun j => if j = i then σ (t i) else t j) := by
  rw [symmAt, pathSpaceEquiv_symm_apply, GenLoop.symmAt, GenLoop.coe_copy]
  rfl

end RelGenLoop

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- Relative cube classes are based homotopy classes in the space of paths to the basepoint. -/
def pathSpaceEquiv : RelHomotopySet N X ≃ HomotopyGroup N X.pathSpace X.pathSpaceBase :=
  Quotient.congr RelGenLoop.pathSpaceEquiv fun _ _ => RelGenLoop.homotopic_pathSpaceEquiv_iff.symm

@[simp]
theorem pathSpaceEquiv_mk (p : RelGenLoop N X) :
    pathSpaceEquiv (mk p) = ⟦RelGenLoop.pathSpaceEquiv p⟧ :=
  rfl

variable [DecidableEq N] [Nonempty N]

/-- Transport the group structure for a cube with a nondistinguished coordinate. -/
noncomputable instance group : Group (RelHomotopySet N X) :=
  pathSpaceEquiv.group

/-- The identification of homotopy classes with those of the path space as groups. -/
noncomputable def pathSpaceMulEquiv :
    RelHomotopySet N X ≃* HomotopyGroup N X.pathSpace X.pathSpaceBase :=
  pathSpaceEquiv.mulEquiv

theorem one_def : (1 : RelHomotopySet N X) = mk RelGenLoop.const := by
  apply pathSpaceMulEquiv.injective
  rw [map_one]
  change (1 : HomotopyGroup N X.pathSpace X.pathSpaceBase) =
    ⟦RelGenLoop.pathSpaceEquiv RelGenLoop.const⟧
  rw [RelGenLoop.pathSpaceEquiv_const, HomotopyGroup.one_def]

/-- Multiplication is concatenation, in the order of `HomotopyGroup.mul_spec`. -/
theorem mul_spec (i : N) (p q : RelGenLoop N X) :
    mk p * mk q = mk (RelGenLoop.transAt i q p) := by
  apply pathSpaceMulEquiv.injective
  rw [map_mul]
  have h (r : RelGenLoop N X) : pathSpaceMulEquiv (mk r) =
      (⟦RelGenLoop.pathSpaceEquiv r⟧ : HomotopyGroup N X.pathSpace X.pathSpaceBase) :=
    pathSpaceEquiv_mk r
  simp only [h, RelGenLoop.transAt, Equiv.apply_symm_apply]
  exact HomotopyGroup.mul_spec

/-- Inversion is reversal of one nondistinguished coordinate. -/
theorem inv_spec (i : N) (p : RelGenLoop N X) :
    (mk p)⁻¹ = mk (RelGenLoop.symmAt i p) := by
  apply pathSpaceMulEquiv.injective
  rw [map_inv]
  have h (r : RelGenLoop N X) : pathSpaceMulEquiv (mk r) =
      (⟦RelGenLoop.pathSpaceEquiv r⟧ : HomotopyGroup N X.pathSpace X.pathSpaceBase) :=
    pathSpaceEquiv_mk r
  simp only [h, RelGenLoop.symmAt, Equiv.apply_symm_apply]
  exact HomotopyGroup.inv_spec

end RelHomotopySet

end

open scoped unitInterval Topology

namespace BasedRelativeCubeGroupTests

private abbrev diskPair : BasedTopPair :=
  ⟨TopPair.ofSubset (X := TopCat.of I) Set.univ, ⟨0, Set.mem_univ _⟩⟩

private noncomputable def disk : RelGenLoop (Fin 1) diskPair := by
  have ht : Continuous fun z : I × (I^(Fin 1)) => z.2 0 :=
    (continuous_apply 0).comp continuous_snd
  let f : C(I × (I^(Fin 1)), I) :=
    ⟨fun z => min (σ z.1) (min (z.2 0) (σ (z.2 0))),
      (unitInterval.continuous_symm.comp continuous_fst).min
        (ht.min (unitInterval.continuous_symm.comp ht))⟩
  refine RelGenLoop.mk f (fun _ => ⟨⟨_, Set.mem_univ _⟩, rfl⟩) ?_
  intro s t h
  change min (σ s) (min (t 0) (σ (t 0))) = 0
  rcases h with rfl | ⟨i, hi⟩
  · simp
  · have e : i = 0 := Subsingleton.elim _ _
    subst i
    rcases hi with hi | hi <;> simp [hi]

private noncomputable def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The first cube contributes a moving value in the first half of concatenation. -/
example :
    RelHomotopySet.mk RelGenLoop.const * RelHomotopySet.mk disk =
      RelHomotopySet.mk (RelGenLoop.transAt 0 disk RelGenLoop.const) ∧
    (RelGenLoop.transAt 0 disk RelGenLoop.const).val (0, fun _ => quarter) = half := by
  refine ⟨RelHomotopySet.mul_spec 0 _ _, ?_⟩
  rw [RelGenLoop.coe_coe, RelGenLoop.transAt_apply, ite_eq_left (show (quarter : ℝ) ≤ 1 / 2 by norm_num [quarter])]
  have hscale : Set.projIcc 0 1 zero_le_one (2 * (quarter : ℝ)) = half := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem _ (show 2 * (quarter : ℝ) ∈ Set.Icc 0 1 from
      ⟨by norm_num [quarter], by norm_num [quarter]⟩)]
    norm_num [quarter, half]
  rw [hscale]
  change min (σ (0 : I)) (min (Function.update (fun _ : Fin 1 => quarter) 0 half 0)
    (σ (Function.update (fun _ : Fin 1 => quarter) 0 half 0))) = half
  have hs : σ half = half := by
    apply Subtype.ext
    change 1 - (1 : ℝ) / 2 = 1 / 2
    norm_num
  simp only [Function.update_self, unitInterval.symm_zero, hs, min_self,
    min_eq_right unitInterval.le_one']

end BasedRelativeCubeGroupTests
