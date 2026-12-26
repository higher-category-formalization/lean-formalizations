module

public import LeanFormalizations.Topology.RelativeCubeHomologyClass
public import LeanFormalizations.Topology.PointedRelativeExactness
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# First-nonzero relative homotopy detection

The detection statement uses the actual subspace inclusion, with integral singular
homology and the relative cube whose free face is its first coordinate. The `Fin n`
index gives degree `n + 1`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

/-- The first-nonzero relative vanishing assertion for an actual topological subspace.
The lower relative terms are required to be trivial at every subspace point. -/
def FirstNonzeroRelativeVanishing : Prop :=
  ∀ (Y : TopCat.{u}) (B : Set Y), PathConnectedSpace Y → SimplyConnectedSpace B →
    ∀ n : ℕ, 0 < n →
      (∀ k < n, ∀ b : B, Subsingleton (RelHomotopySet (Fin k) ⟨TopPair.ofSubset B, b⟩)) →
      IsZero ((TopPair.toSSetPair.obj (TopPair.ofSubset B)).homology
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)) →
      ∀ b : B, Subsingleton (RelHomotopySet (Fin n) ⟨TopPair.ofSubset B, b⟩)
