module

public import LeanFormalizations.Topology.RelativeHurewiczDetection
public import LeanFormalizations.Topology.RelativeCubeChainClass
public import LeanFormalizations.Topology.CoherentCubeCompression
public import LeanFormalizations.Topology.RelativeCubicalBoundaryWitness
public import LeanFormalizations.Topology.RelativeCubicalComparison
public import LeanFormalizations.Topology.RelativeSingularCoefficientComparison

/-!
# Detecting the first possible relative homotopy group

Use vanishing relative singular homology to write each cube as a cubical
boundary modulo the embedded subspace. Apply coherent compression in the
lower degrees and the signed face relation in the actual based class group.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe u

namespace RelHomotopySet

/-- If all lower relative homotopy terms vanish and the embedded subspace is simply connected,
vanishing integral relative singular homology in degree `n + 2` detects vanishing of the actual
relative term in that degree. -/
theorem subsingleton_of_isZero_relativeSingularHomology (X : BasedTopPair.{u})
    [PathConnectedSpace X.pair.fst] [SimplyConnectedSpace X.pair.snd] (n : ℕ)
    (hLower : ∀ k < n + 1, Subsingleton (RelHomotopySet (Fin k) X))
    (hH : IsZero ((TopPair.toSSetPair.obj X.pair).homology
      (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2))) :
    Subsingleton (RelHomotopySet (Fin (n + 1)) X) := by
  let R := ULift.{u} ℤ
  let S := TopPair.toSSetPair.obj X.pair
  let F := SSetPair.liftedIntToAddCommGrp.{u}
  have hM : IsZero (S.homology (ModuleCat.of R R) (n + 2)) :=
    IsZero.of_full_of_faithful_of_isZero F _
      (hH.of_iso ((SSetPair.liftedIntRelativeHomologyIso.{u} (n + 2)).app S))
  have hC : IsZero ((X.pair.cubicalChainComplex R).homology (n + 2)) :=
    hM.of_iso (X.pair.cubicalToSingularHomologyIso R (n + 2))
  let D : Cube.SubspaceCubeDeformation (range X.pair.map) (n + 2) :=
    Cube.relativeCubeDeformation
      (fun x ↦ ⟨X.basepoint, PathConnectedSpace.joined (X.pair.map X.basepoint) x⟩)
      (fun k hk ↦ hLower k (by omega))
  suffices ∀ a : RelHomotopySet (Fin (n + 1)) X, a = default from
    ⟨fun a b ↦ (this a).trans (this b).symm⟩
  intro a
  obtain ⟨p, rfl⟩ := RelHomotopySet.mk_surjective a
  let c := RelGenLoop.toSingularCube p
  have hc := RelGenLoop.mapsTo_toSingularCube p
  obtain ⟨w, v, h⟩ := X.pair.exists_cubicalBoundary_add_map_of_isZero_homology c hc hC
  have hClass := Cube.fullBoundaryClass_eq_default_of_cubical_boundary
    (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom n D hc w v h
  exact (Cube.fullBoundaryClass_toSingularCube p).symm.trans hClass

end RelHomotopySet

/-- An actual simply connected subspace satisfies first-nonzero relative vanishing detection. -/
theorem firstNonzeroRelativeVanishing : FirstNonzeroRelativeVanishing.{u} := by
  intro Y B hY hB n hn hLower hH b
  let X : BasedTopPair.{u} := ⟨TopPair.ofSubset B, b⟩
  let : PathConnectedSpace X.pair.fst := hY
  let : SimplyConnectedSpace X.pair.snd := hB
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n =>
    exact RelHomotopySet.subsingleton_of_isZero_relativeSingularHomology X n
      (fun k hk ↦ hLower k hk b) hH
