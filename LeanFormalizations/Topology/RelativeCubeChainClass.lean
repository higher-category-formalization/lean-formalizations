module

public import LeanFormalizations.Topology.RelativeCubeClassSubdivision
public import LeanFormalizations.Topology.RelativeCubicalCompressionChains

import Mathlib.Algebra.Module.RingHom

/-!
# Based relative classes of normalized cubical chains

The class of a full-boundary cube extends by the distinguished point to all
other cubes and vanishes on degeneracies and chains in the subspace.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped Topology unitInterval BigOperators

universe u

namespace Cube

variable {X : BasedTopPair.{u}} {n : ℕ} [SimplyConnectedSpace X.pair.snd]

/-- The full-boundary class of a cube, extended by the distinguished point when its
boundary does not lie in the subspace. -/
def classOrDefault (c : SingularCube X.pair.fst (n + 1)) : RelHomotopySet (Fin n) X :=
  open scoped Classical in
  if hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map) then fullBoundaryClass c hc else default

@[simp]
theorem classOrDefault_of_mapsTo {c : SingularCube X.pair.fst (n + 1)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map)) :
    classOrDefault (X := X) c = fullBoundaryClass c hc := by
  simp [classOrDefault, hc]

@[simp]
theorem classOrDefault_of_range_subset {c : SingularCube X.pair.fst (n + 1)}
    (hc : range c ⊆ range X.pair.map) : classOrDefault (X := X) c = default := by
  rw [classOrDefault_of_mapsTo (fun _ _ ↦ hc (mem_range_self _)), fullBoundaryClass_eq_default_of_range_subset hc]

/-- A degenerate cube whose boundary lands in the subspace is wholly contained in it. -/
theorem classOrDefault_of_isDegenerate {c : SingularCube X.pair.fst (n + 1)}
    (hd : SingularCube.IsDegenerate c) : classOrDefault (X := X) c = default := by
  classical
  by_cases hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range X.pair.map)
  · obtain ⟨j, hj⟩ := SingularCube.isDegenerate_iff.1 hd
    apply classOrDefault_of_range_subset
    rintro _ ⟨x, rfl⟩
    have hwall : Function.update x j 0 ∈ Cube.boundary (Fin (n + 1)) := ⟨j, Or.inl (by simp)⟩
    exact hj.apply_update x 0 ▸ hc hwall
  · simp [classOrDefault, hc]

end Cube

namespace NormalizedCubicalChain

variable (X : BasedTopPair.{u}) [SimplyConnectedSpace X.pair.snd]

private theorem classOfDegenerate_eq_zero (n : ℕ) (c : SingularCube X.pair.fst (n + 2))
    (hc : SingularCube.IsDegenerate c) :
    Additive.ofMul (Cube.classOrDefault (X := X) c) = 0 := by
  rw [Cube.classOrDefault_of_isDegenerate hc]
  change RelHomotopySet.mk RelGenLoop.const = (1 : RelHomotopySet (Fin (n + 1)) X)
  exact (RelHomotopySet.one_def (X := X)).symm

private def relativeClassLinear {R : Type*} [Ring R] (coefficients : R →+* ℤ) (n : ℕ) :
    letI := RelHomotopySet.commGroupOfSimplyConnected X n
    letI := Module.compHom (Additive (RelHomotopySet (Fin (n + 1)) X)) coefficients
    NormalizedCubicalChain X.pair.fst R (n + 2) →ₗ[R] Additive (RelHomotopySet (Fin (n + 1)) X) := by
  letI := RelHomotopySet.commGroupOfSimplyConnected X n
  letI := Module.compHom (Additive (RelHomotopySet (Fin (n + 1)) X)) coefficients
  exact desc (fun c ↦ Additive.ofMul (Cube.classOrDefault (X := X) c)) (classOfDegenerate_eq_zero X n)

/-- Assign a normalized cubical chain its actual based relative class. The coefficient map
identifies the integer action, including when the coefficient ring is the universe lift of `ℤ`. -/
def relativeClassHom {R : Type*} [Ring R] (coefficients : R →+* ℤ) (n : ℕ) :
    NormalizedCubicalChain X.pair.fst R (n + 2) →+ Additive (RelHomotopySet (Fin (n + 1)) X) := by
  letI := RelHomotopySet.commGroupOfSimplyConnected X n
  letI := Module.compHom (Additive (RelHomotopySet (Fin (n + 1)) X)) coefficients
  exact (relativeClassLinear X coefficients n).toAddMonoidHom

@[simp]
theorem relativeClassHom_ofCube {R : Type*} [Ring R] (coefficients : R →+* ℤ) (n : ℕ)
    (c : SingularCube X.pair.fst (n + 2)) : relativeClassHom X coefficients n (ofCube X.pair.fst R c) =
      Additive.ofMul (Cube.classOrDefault (X := X) c) := by
  let := RelHomotopySet.commGroupOfSimplyConnected X n
  let := Module.compHom (Additive (RelHomotopySet (Fin (n + 1)) X)) coefficients
  unfold relativeClassHom relativeClassLinear
  exact desc_ofCube _ (classOfDegenerate_eq_zero X n) c

/-- Applying the class map after pushing a cubical chain forward from the embedded subspace
always gives zero. -/
theorem relativeClassHom_map_eq_zero {R : Type*} [Ring R] (coefficients : R →+* ℤ) (n : ℕ)
    (w : NormalizedCubicalChain X.pair.snd R (n + 2)) :
    relativeClassHom X coefficients n (map R X.pair.map.hom (n + 2) w) = 0 := by
  let := RelHomotopySet.commGroupOfSimplyConnected X n
  let := Module.compHom (Additive (RelHomotopySet (Fin (n + 1)) X)) coefficients
  have h : (relativeClassLinear X coefficients n).comp (map R X.pair.map.hom (n + 2)) = 0 := by
    apply linearMap_ext
    intro c
    have hc : Set.range (X.pair.map.hom.comp c) ⊆ Set.range X.pair.map := by
      rintro _ ⟨x, rfl⟩
      exact ⟨c x, rfl⟩
    change relativeClassHom X coefficients n (map R X.pair.map.hom (n + 2) (ofCube X.pair.snd R c)) = 0
    rw [map_ofCube, relativeClassHom_ofCube, Cube.classOrDefault_of_range_subset hc]
    change RelHomotopySet.mk RelGenLoop.const = (1 : RelHomotopySet (Fin (n + 1)) X)
    exact (RelHomotopySet.one_def (X := X)).symm
  exact DFunLike.congr_fun h w

/-- The class map acts on coefficients through the given map to the integers. -/
theorem relativeClassHom_smul {R : Type*} [Ring R] (coefficients : R →+* ℤ) (n : ℕ)
    (r : R) (w : NormalizedCubicalChain X.pair.fst R (n + 2)) :
    relativeClassHom X coefficients n (r • w) = coefficients r • relativeClassHom X coefficients n w := by
  let := RelHomotopySet.commGroupOfSimplyConnected X n
  let := Module.compHom (Additive (RelHomotopySet (Fin (n + 1)) X)) coefficients
  exact (relativeClassLinear X coefficients n).map_smul r w

/-- The normalized class map kills the cubical boundary of every cube whose codimension-two
faces map into the embedded subspace. -/
theorem relativeClassHom_boundary_ofCube {R : Type*} [Ring R] (coefficients : R →+* ℤ) (n : ℕ)
    (c : SingularCube X.pair.fst (n + 3)) (hc : Cube.EdgesMapTo (range X.pair.map) c) :
    relativeClassHom X coefficients n (boundary X.pair.fst R (n + 2) (ofCube X.pair.fst R c)) = 0 := by
  let := RelHomotopySet.commGroupOfSimplyConnected X n
  let value (g : SingularCube X.pair.fst (n + 2)) := Additive.ofMul (Cube.classOrDefault (X := X) g)
  have hSubspace (g : SingularCube X.pair.fst (n + 2)) (hg : range g ⊆ range X.pair.map) : value g = 0 := by
    change Additive.ofMul (Cube.classOrDefault (X := X) g) = 0
    rw [Cube.classOrDefault_of_range_subset hg]
    change RelHomotopySet.mk RelGenLoop.const = (1 : RelHomotopySet (Fin (n + 1)) X)
    exact (RelHomotopySet.one_def (X := X)).symm
  have hHomotopy (g h : SingularCube X.pair.fst (n + 2))
      (H : g.HomotopicWith h fun f ↦ MapsTo f (Cube.boundary (Fin (n + 2))) (range X.pair.map)) :
      value g = value h := by
    obtain ⟨F⟩ := H
    have hg : MapsTo g (Cube.boundary (Fin (n + 2))) (range X.pair.map) := by simpa using F.prop 0
    have hh : MapsTo h (Cube.boundary (Fin (n + 2))) (range X.pair.map) := by simpa using F.prop 1
    change Additive.ofMul (Cube.classOrDefault (X := X) g) = Additive.ofMul (Cube.classOrDefault (X := X) h)
    rw [Cube.classOrDefault_of_mapsTo hg, Cube.classOrDefault_of_mapsTo hh, Cube.fullBoundaryClass_congr hg hh ⟨F⟩]
  have hSweep (g : SingularCube X.pair.fst (n + 2))
      (hg : MapsTo g (Cube.boundary (Fin (n + 2))) (range X.pair.map))
      (i j : Fin (n + 2)) (hij : i ≠ j) : value (g.comp (Cube.cubeOnSquare i j Cube.squareSweep)) = -value g := by
    let swept := g.comp (Cube.cubeOnSquare i j Cube.squareSweep)
    have hgs : MapsTo swept (Cube.boundary (Fin (n + 2))) (range X.pair.map) :=
      fun _ hz ↦ hg (Cube.mapsTo_cubeOnSquare hij Cube.mapsTo_squareSweep hz)
    change Additive.ofMul (Cube.classOrDefault (X := X) swept) = -Additive.ofMul (Cube.classOrDefault (X := X) g)
    rw [Cube.classOrDefault_of_mapsTo hg, Cube.classOrDefault_of_mapsTo hgs]
    exact congrArg Additive.ofMul (Cube.fullBoundaryClass_cubeOnSquare_squareSweep hg hij)
  have hSplit (g : SingularCube X.pair.fst (n + 2))
      (hg : MapsTo g (Cube.boundary (Fin (n + 2))) (range X.pair.map)) (i : Fin (n + 2))
      (hi : ∀ z, (z i : ℝ) = 1 / 2 → g z ∈ range X.pair.map) :
      value g = value (g.comp (Cube.cubeLeftHalf i)) + value (g.comp (Cube.cubeRightHalf i)) := by
    obtain ⟨hL, hR, h⟩ := Cube.fullBoundaryClass_split hg i hi
    change Additive.ofMul (Cube.classOrDefault (X := X) g) =
      Additive.ofMul (Cube.classOrDefault (X := X) _) + Additive.ofMul (Cube.classOrDefault (X := X) _)
    rw [Cube.classOrDefault_of_mapsTo hg, Cube.classOrDefault_of_mapsTo hL, Cube.classOrDefault_of_mapsTo hR, h]
    exact add_comm _ _
  have hface (j : Fin (n + 3)) (t : I) : c.face j t = Cube.faceAt j t c := by
    apply ContinuousMap.ext
    intro z
    rw [SingularCube.face_apply, Cube.faceAt_apply]
  rw [boundary_ofCube, map_sum]
  simp only [relativeClassHom_smul, map_pow, map_neg, map_one, map_sub, relativeClassHom_ofCube, hface]
  exact Cube.sum_signed_face_values_eq_zero value hSubspace hHomotopy hSweep hSplit hc

/-- After coherent compression below the class degree, the actual class map kills all cubical
boundaries of endpoint chains. The endpoint of each source cube has its codimension-two faces
in the subspace. -/
theorem relativeClassHom_boundary_endChain {R : Type u} [Ring R] (coefficients : R →+* ℤ) (n : ℕ)
    (D : Cube.SubspaceCubeDeformation (range X.pair.map) (n + 2))
    (w : NormalizedCubicalChain X.pair.fst R (n + 3)) :
    relativeClassHom X coefficients n (boundary X.pair.fst R (n + 2) (D.endChain R (n + 3) w)) = 0 := by
  let := RelHomotopySet.commGroupOfSimplyConnected X n
  let := Module.compHom (Additive (RelHomotopySet (Fin (n + 1)) X)) coefficients
  have h : (relativeClassLinear X coefficients n).comp
      ((boundary X.pair.fst R (n + 2)).comp (D.endChain R (n + 3))) = 0 := by
    apply linearMap_ext
    intro c
    change relativeClassHom X coefficients n (boundary X.pair.fst R (n + 2)
      (D.endChain R (n + 3) (ofCube X.pair.fst R c))) = 0
    rw [D.endChain_ofCube]
    apply relativeClassHom_boundary_ofCube
    apply Cube.edgesMapTo_iff.2
    intro j t ht z hz
    rw [Cube.faceAt_apply, D.endCube_apply, D.homotopy_insertNth c j ht]
    exact D.mapsTo_boundary (m := n + 1) (Nat.lt_succ_self _) (c.face j t) hz
  exact DFunLike.congr_fun h w

end NormalizedCubicalChain

namespace Cube

open NormalizedCubicalChain

variable {X : BasedTopPair.{u}} [SimplyConnectedSpace X.pair.snd]

/-- A full-boundary cube that is a normalized cubical boundary modulo subspace chains has
trivial based class when the lower-dimensional cubes coherently compress into the subspace. -/
theorem fullBoundaryClass_eq_default_of_cubical_boundary {R : Type u} [Ring R]
    (coefficients : R →+* ℤ) (n : ℕ)
    (D : SubspaceCubeDeformation (range X.pair.map) (n + 2))
    {c : SingularCube X.pair.fst (n + 2)}
    (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range X.pair.map))
    (w : NormalizedCubicalChain X.pair.fst R (n + 3))
    (v : NormalizedCubicalChain X.pair.snd R (n + 2))
    (hwv : ofCube X.pair.fst R c = NormalizedCubicalChain.boundary X.pair.fst R (n + 2) w + map R X.pair.map.hom (n + 2) v) :
    fullBoundaryClass c hc = default := by
  have hEnd : MapsTo (D.endCube c) (Cube.boundary (Fin (n + 2))) (range X.pair.map) :=
    D.mapsTo_endCube_boundary (Nat.lt_succ_self _) c
  have H : c.HomotopicWith (D.endCube c) fun f ↦ MapsTo f (Cube.boundary (Fin (n + 2))) (range X.pair.map) := by
    refine ⟨{ toContinuousMap := D.homotopy c
              map_zero_left := D.homotopy_zero c
              map_one_left := fun z ↦ (D.endCube_apply c z).symm
              prop' := fun t z hz ↦ ?_ }⟩
    obtain ⟨j, hj⟩ := hz
    change D.homotopy c (t, z) ∈ range X.pair.map
    rw [← Fin.insertNth_self_removeNth j z, D.homotopy_insertNth c j hj]
    have hr : range (c.comp (insertFace j (z j))) ⊆ range X.pair.map := by
      rintro _ ⟨y, rfl⟩
      change c (j.insertNth (z j) y) ∈ range X.pair.map
      exact hc ⟨j, by simpa using hj⟩
    rw [D.homotopy_of_range_subset hr]
    exact hr (mem_range_self _)
  have hDcomm : D.endChain R (n + 2) (NormalizedCubicalChain.boundary X.pair.fst R (n + 2) w) =
      NormalizedCubicalChain.boundary X.pair.fst R (n + 2) (D.endChain R (n + 3) w) := by
    have h := ConcreteCategory.congr_hom ((D.endChainMap R).comm (n + 3) (n + 2)) w
    change ((normalizedCubicalChainComplex R).obj X.pair.fst).d (n + 3) (n + 2)
          (D.endChain R (n + 3) w) =
        D.endChain R (n + 2) (((normalizedCubicalChainComplex R).obj X.pair.fst).d (n + 3) (n + 2) w) at h
    rw [normalizedCubicalChainComplex_d_apply, normalizedCubicalChainComplex_d_apply] at h
    exact h.symm
  let P := X.pair
  let oldChain := map R X.pair.map.hom (n + 2) v
  let π := P.cubicalChainComplexπ R
  have hπold : π.f (n + 2) oldChain = 0 :=
    (P.cubicalChainComplexπ_apply_eq_zero_iff R oldChain).2 ⟨v, rfl⟩
  have hπnew : π.f (n + 2) (D.endChain R (n + 2) oldChain) = 0 := by
    have h := congrArg (fun f : (normalizedCubicalChainComplex R).obj P.fst ⟶ P.cubicalChainComplex R ↦
      f.f (n + 2)) (D.π_relEndChainMap R)
    have h' := ConcreteCategory.congr_hom h oldChain
    change (D.relEndChainMap R).f (n + 2) (π.f (n + 2) oldChain) = _ at h'
    exact h'.symm.trans (by rw [hπold, map_zero])
  obtain ⟨v', hv'⟩ := (P.cubicalChainComplexπ_apply_eq_zero_iff R _).1 hπnew
  let L := relativeClassHom X coefficients n
  have heq := congrArg (fun t ↦ L (D.endChain R (n + 2) t)) hwv
  have hz : L (ofCube X.pair.fst R (D.endCube c)) = 0 := by
    change L (D.endChain R (n + 2) (ofCube X.pair.fst R c)) = _ at heq
    rw [D.endChain_ofCube, map_add, map_add, hDcomm] at heq
    rw [heq, relativeClassHom_boundary_endChain X coefficients n D, ← hv', relativeClassHom_map_eq_zero, add_zero]
  change relativeClassHom X coefficients n (ofCube X.pair.fst R (D.endCube c)) = 0 at hz
  rw [relativeClassHom_ofCube, classOrDefault_of_mapsTo hEnd] at hz
  have h : fullBoundaryClass (D.endCube c) hEnd = (1 : RelHomotopySet (Fin (n + 1)) X) :=
    Additive.ofMul.injective hz
  exact (fullBoundaryClass_congr hc hEnd H).trans (h.trans RelHomotopySet.one_def)

end Cube
