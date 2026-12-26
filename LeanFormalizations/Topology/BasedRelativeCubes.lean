/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopPair
public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Based relative cubes

For a based topological pair `(X, A, a₀)`, a relative cube is a continuous map from
`I × I^N` to `X`. Its zero face lands in `A`, while its opposite face and its sides
are fixed at the image of `a₀`. When `N = Fin n`, the relative homotopy set has degree
`n + 1`. Restricting to the zero face gives a based cube in `A` and descends to
homotopy classes.

Adapted from the Tau Ceti contributors' [relative homotopy sets](
https://github.com/TauCetiProject/TauCeti/blob/1f9b4414105d86e487a4ac4c3d3397076a44d0d2/TauCeti/AlgebraicTopology/Homotopy/Relative/Basic.lean).
This adaptation uses Mathlib's `TopPair` with a chosen point, and factors maps through its
embedding using the induced topology.
-/

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy

universe u v

namespace TopPair

/-- Lift a continuous map through the embedding of a topological pair when its image is
contained in the subspace. -/
noncomputable def liftContinuousMap (P : TopPair.{u}) {T : Type v} [TopologicalSpace T]
    (f : C(T, P.fst)) (hf : ∀ t, f t ∈ Set.range P.map) : C(T, P.snd) where
  toFun t := (hf t).choose
  continuous_toFun := P.isEmbedding_map.continuous_iff.mpr
    (by
      convert f.continuous using 1
      exact funext fun t => (hf t).choose_spec)

@[simp]
theorem map_liftContinuousMap_apply (P : TopPair.{u}) {T : Type v} [TopologicalSpace T]
    (f : C(T, P.fst)) (hf : ∀ t, f t ∈ Set.range P.map) (t : T) :
    P.map (P.liftContinuousMap f hf t) = f t :=
  (hf t).choose_spec

end TopPair

/-- A topological pair with a basepoint in its embedded subspace. -/
structure BasedTopPair where
  /-- The ambient space, subspace and embedding. -/
  pair : TopPair.{u}
  /-- The chosen point in the subspace. -/
  basepoint : pair.snd

/-- The face conditions on a relative cube. There is one free face in the subspace. -/
def RelGenLoop (N : Type v) (X : BasedTopPair.{u}) : Set C(I × (I^N), X.pair.fst) :=
  {p | (∀ t, p (0, t) ∈ Set.range X.pair.map) ∧
    ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = X.pair.map X.basepoint}

namespace RelGenLoop

variable {N : Type v} {X : BasedTopPair.{u}}

instance : FunLike (RelGenLoop N X) (I × (I^N)) X.pair.fst where
  coe p := p.val
  coe_injective _ _ h := Subtype.ext (ContinuousMap.ext (congrFun h))

@[simp]
theorem coe_coe (p : RelGenLoop N X) : ⇑(p : C(I × (I^N), X.pair.fst)) = p :=
  rfl

@[ext]
theorem ext {p q : RelGenLoop N X} (h : ∀ z, p z = q z) : p = q :=
  DFunLike.ext p q h

/-- Construct a relative cube from a continuous map and its face conditions. -/
def mk (p : C(I × (I^N), X.pair.fst)) (h₀ : ∀ t, p (0, t) ∈ Set.range X.pair.map)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = X.pair.map X.basepoint) :
    RelGenLoop N X :=
  ⟨p, h₀, h₁⟩

@[simp]
theorem mk_apply (p : C(I × (I^N), X.pair.fst)) (h₀ h₁) (z : I × (I^N)) :
    (mk p h₀ h₁ : RelGenLoop N X) z = p z :=
  rfl

theorem apply_zero_mem_range (p : RelGenLoop N X) (t : I^N) :
    p (0, t) ∈ Set.range X.pair.map :=
  p.property.1 t

@[simp]
theorem apply_one (p : RelGenLoop N X) (t : I^N) :
    p (1, t) = X.pair.map X.basepoint :=
  p.property.2 1 t (Or.inl rfl)

theorem apply_of_mem_boundary (p : RelGenLoop N X) (s : I) {t : I^N}
    (ht : t ∈ Cube.boundary N) : p (s, t) = X.pair.map X.basepoint :=
  p.property.2 s t (Or.inr ht)

/-- The constant cube at the image of the basepoint. -/
def const : RelGenLoop N X :=
  ⟨ContinuousMap.const _ (X.pair.map X.basepoint), fun _ => Set.mem_range_self _, fun _ _ _ => rfl⟩

@[simp]
theorem const_apply (z : I × (I^N)) : (const : RelGenLoop N X) z = X.pair.map X.basepoint :=
  rfl

/-- A homotopy through relative cubes. The distinguished face may vary inside the subspace. -/
abbrev Homotopy (p q : RelGenLoop N X) :=
  ContinuousMap.HomotopyWith p.val q.val (· ∈ RelGenLoop N X)

/-- Two relative cubes are homotopic if there is a homotopy through relative cubes. -/
def Homotopic (p q : RelGenLoop N X) : Prop :=
  Nonempty (Homotopy p q)

/-- The equivalence relation of homotopy through relative cubes. -/
instance setoid (N : Type v) (X : BasedTopPair.{u}) : Setoid (RelGenLoop N X) where
  r := Homotopic
  iseqv := ⟨fun p => ContinuousMap.HomotopicWith.refl _ p.property,
    fun h => ContinuousMap.HomotopicWith.symm h,
    fun h₀ h₁ => ContinuousMap.HomotopicWith.trans h₀ h₁⟩

/-- Restrict a relative cube to the zero face, as a based cube in the subspace. -/
noncomputable def boundary (p : RelGenLoop N X) : Ω^ N X.pair.snd X.basepoint :=
  ⟨X.pair.liftContinuousMap
      ⟨fun t => p (0, t), p.val.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (apply_zero_mem_range p),
    fun t ht => X.pair.isEmbedding_map.injective <|
      (X.pair.map_liftContinuousMap_apply _ _ t).trans (apply_of_mem_boundary p 0 ht)⟩

@[simp]
theorem map_boundary_apply (p : RelGenLoop N X) (t : I^N) :
    X.pair.map (RelGenLoop.boundary p t) = p (0, t) :=
  X.pair.map_liftContinuousMap_apply _ _ t

@[simp]
theorem boundary_const : boundary (const : RelGenLoop N X) = GenLoop.const := by
  ext t
  apply X.pair.isEmbedding_map.injective
  rw [map_boundary_apply, const_apply, GenLoop.const_apply]

/-- A homotopy through relative cubes restricts to a homotopy in the subspace fixed on the
boundary of the zero face. -/
theorem Homotopic.boundary {p q : RelGenLoop N X} (h : Homotopic p q) :
    GenLoop.Homotopic (RelGenLoop.boundary p) (RelGenLoop.boundary q) := by
  obtain ⟨F⟩ := h
  let G : C(I × (I^N), X.pair.fst) :=
    ⟨fun z => F (z.1, (0, z.2)),
      F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  have hG (z : I × (I^N)) : G z ∈ Set.range X.pair.map := (F.prop z.1).1 z.2
  refine ⟨{ toContinuousMap := X.pair.liftContinuousMap G hG
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun r t ht => ?_ }⟩
  · apply X.pair.isEmbedding_map.injective
    change X.pair.map (X.pair.liftContinuousMap G hG (0, t)) = X.pair.map (RelGenLoop.boundary p t)
    rw [TopPair.map_liftContinuousMap_apply, map_boundary_apply]
    exact F.apply_zero (0, t)
  · apply X.pair.isEmbedding_map.injective
    change X.pair.map (X.pair.liftContinuousMap G hG (1, t)) = X.pair.map (RelGenLoop.boundary q t)
    rw [TopPair.map_liftContinuousMap_apply, map_boundary_apply]
    exact F.apply_one (0, t)
  · apply X.pair.isEmbedding_map.injective
    change X.pair.map (X.pair.liftContinuousMap G hG (r, t)) = X.pair.map (RelGenLoop.boundary p t)
    rw [TopPair.map_liftContinuousMap_apply, map_boundary_apply, apply_of_mem_boundary p 0 ht]
    exact (F.prop r).2 0 t (Or.inr ht)

end RelGenLoop

/-- The pointed relative homotopy set, in degree `n + 1` when `N = Fin n`. -/
def RelHomotopySet (N : Type v) (X : BasedTopPair.{u}) : Type (max u v) :=
  Quotient (RelGenLoop.setoid N X)

namespace RelHomotopySet

variable {N : Type v} {X : BasedTopPair.{u}}

/-- Take the homotopy class of a relative cube. -/
def mk (p : RelGenLoop N X) : RelHomotopySet N X :=
  Quotient.mk _ p

theorem mk_surjective : Function.Surjective (mk : RelGenLoop N X → RelHomotopySet N X) :=
  Quotient.mk_surjective

theorem mk_eq_mk {p q : RelGenLoop N X} : mk p = mk q ↔ RelGenLoop.Homotopic p q :=
  Quotient.eq

instance : Inhabited (RelHomotopySet N X) :=
  ⟨mk RelGenLoop.const⟩

/-- The boundary of a relative homotopy class in the absolute homotopy set of the subspace. -/
noncomputable def boundary : RelHomotopySet N X → HomotopyGroup N X.pair.snd X.basepoint :=
  Quotient.map RelGenLoop.boundary fun _ _ h => RelGenLoop.Homotopic.boundary h

@[simp]
theorem boundary_mk (p : RelGenLoop N X) : boundary (mk p) = ⟦RelGenLoop.boundary p⟧ :=
  rfl

@[simp]
theorem boundary_default :
    boundary (default : RelHomotopySet N X) = ⟦(GenLoop.const : Ω^ N X.pair.snd X.basepoint)⟧ := by
  change boundary (mk RelGenLoop.const) = _
  rw [boundary_mk, RelGenLoop.boundary_const]

end RelHomotopySet
