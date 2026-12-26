module

public import LeanFormalizations.Topology.BasedRelativeCubeGroup
public import LeanFormalizations.Topology.PointedRelativeExactness
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Commutativity of relative homotopy groups with a simply connected subspace

Degree two uses the surjection from the commutative absolute homotopy group.
In higher degrees, the path-space model directly gives commutativity.
-/

public section

noncomputable section

open scoped unitInterval Topology Topology.Homotopy

universe u v

namespace RelGenLoop

variable {N : Type v} [DecidableEq N] {X : BasedTopPair.{u}}

private theorem splitCube_symm_update (s : I) (z : I^N) (i : N) (t : I) :
    splitCube.symm (s, Function.update z i t) = Function.update (splitCube.symm (s, z)) (some i) t := by
  funext j
  cases j with
  | none => simp [splitCube, Equiv.piOptionEquivProd]
  | some j =>
    change Function.update z i t j = Function.update (splitCube.symm (s, z)) (some i) t (some j)
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (fun h ↦ hj (Option.some.inj h))]
      rfl

private theorem ofGenLoop_transAt (i : N)
    (p q : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) :
    ofGenLoop (GenLoop.transAt (some i) p q) = transAt i (ofGenLoop p) (ofGenLoop q) := by
  ext ⟨s, t⟩
  rw [transAt_apply, ofGenLoop_apply, GenLoop.transAt, GenLoop.coe_copy]
  change (if (t i : ℝ) ≤ 1 / 2 then _ else _) = _
  split_ifs <;> simp only [ofGenLoop_apply, splitCube_symm_update] <;> rfl

end RelGenLoop

namespace RelHomotopySet

variable {N : Type v} [DecidableEq N] [Nonempty N] {X : BasedTopPair.{u}}

/-- The absolute-to-relative map preserves the group operations in positive relative degree. -/
def ofHomotopyGroupMonoidHom :
    HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint) →* RelHomotopySet N X where
  toFun := ofHomotopyGroup
  map_one' := by
    rw [HomotopyGroup.one_def, ofHomotopyGroup_mk, RelGenLoop.ofGenLoop_const, one_def]
  map_mul' := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h p q =>
      let i : N := Classical.choice ‹Nonempty N›
      let a : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint) := ⟦p⟧
      let b : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint) := ⟦q⟧
      have hpq : a * b = ⟦GenLoop.transAt (some i) q p⟧ := HomotopyGroup.mul_spec
      calc
        ofHomotopyGroup (a * b) = mk (RelGenLoop.ofGenLoop (GenLoop.transAt (some i) q p)) :=
          congrArg ofHomotopyGroup hpq
        _ = mk (RelGenLoop.transAt i (RelGenLoop.ofGenLoop q) (RelGenLoop.ofGenLoop p)) :=
          congrArg mk (RelGenLoop.ofGenLoop_transAt i q p)
        _ = ofHomotopyGroup a * ofHomotopyGroup b :=
          (mul_spec i (RelGenLoop.ofGenLoop p) (RelGenLoop.ofGenLoop q)).symm

variable (X)

/-- A simply connected subspace makes the based relative homotopy group commutative, including
relative degree two. This equips the existing multiplication with the commutativity proof. -/
@[expose, instance_reducible] def commGroupOfSimplyConnected (n : ℕ) [SimplyConnectedSpace X.pair.snd] :
    CommGroup (RelHomotopySet (Fin (n + 1)) X) :=
  { RelHomotopySet.group with
    mul_comm := by
      intro a b
      cases n with
      | zero =>
        have hsub : Subsingleton (HomotopyGroup (Fin 1) X.pair.snd X.basepoint) :=
          (homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).subsingleton
        have hsurj : Function.Surjective (ofHomotopyGroupMonoidHom (X := X) (N := Fin 1)) :=
          fun r ↦ mem_range_ofHomotopyGroup_iff.2 (hsub.elim _ _)
        obtain ⟨p, rfl⟩ := hsurj a
        obtain ⟨q, rfl⟩ := hsurj b
        rw [← map_mul, ← map_mul, mul_comm p q]
      | succ n =>
        apply pathSpaceMulEquiv.injective
        simp only [map_mul]
        exact mul_comm _ _ }

end RelHomotopySet
